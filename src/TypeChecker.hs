module TypeChecker where

import Utils
import DSALang.Abs
import qualified Annotated as A
import qualified Data.Map as Map
import Data.Map (Map)
import Data.List (singleton)
import Data.Maybe (catMaybes)
import Control.Monad (forM, unless, zipWithM, when)
import Prelude hiding (init, abs)

import Contexts (buildΣ)
import Print (showid, showListWith, printTree)

-- return type of given var in given env (if it exists)
lookupVar :: Γ -> VarName -> Either TypeError A.Type
lookupVar [] v = Left $ "Variable " ++ showid v ++ " not in scope"
lookupVar (inner:outer) v = case Map.lookup v inner of
  Just ty -> Right ty
  Nothing -> lookupVar outer v

-- return field type of class, instantiated with given type arguments
lookupField :: ClassInfo -> CName -> [A.Type] -> FieldName
          -> Either TypeError A.Type
lookupField classInfo cn ts fld = do
    let fldmap = thd4 $ fromJust' cn "classInfo" $ Map.lookup cn classInfo
    case Map.lookup fld fldmap of
        Just fldt -> -- generic type, needs to be instantiated
            let cparams = fst4 $ fromJust' cn "classInfo" $ Map.lookup cn classInfo
                substMap = Map.fromList (zip cparams ts)
                fldtInst = substAType substMap fldt
            in Right fldtInst
        Nothing -> Left $
            "Class " ++ showid cn ++ " has no field named " ++ showid fld

-- return signature of (top-level) function, instantiated with given type arguments
lookupFun :: FSigs -> FName -> [A.Type] -> ([A.Type], A.Type)
lookupFun sig f ts =
    let (fparams, _, args, ret) = fromJust' f "sig" $ Map.lookup f sig
        substMap = Map.fromList $ zip fparams ts
        (A.MSig _ argTypes retType) = substMSig substMap (A.MSig f args ret)
    in  (argTypes, retType)

-- return signature of abstract method, instantiated with given type arguments
lookupAbsMethod :: AbsInfo -> AbsName -> [A.Type] -> MethodName
                -> Either TypeError ([A.Type], A.Type)
lookupAbsMethod absInfo an ts mn = do
    let (aparams, amethodMap) = fromJust' an "absInfo" $ Map.lookup an absInfo
        substMap = Map.fromList $ zip aparams ts
    case Map.lookup mn amethodMap of
        Nothing -> Left $ "Abstract type " ++ showid an ++
                    " has no method named " ++ showid mn
        Just sig -> do
            let (A.MSig _ argTypes retType) = substMSig substMap sig
            return (argTypes,retType)

-- return signature of class method, instantiated with given type arguments
lookupClassMethod :: ClassInfo -> CName -> [A.Type] -> MethodName
                -> Either TypeError ([A.Type], A.Type)
lookupClassMethod classInfo cn ts mn = do
    let (cparams, _, _, cmethodMap) = fromJust' cn "classInfo" $
                                    Map.lookup cn classInfo
        substMap = Map.fromList $ zip cparams ts
    case Map.lookup mn cmethodMap of
        Nothing -> Left $
            "Class " ++ showid cn ++ " has no method named " ++ showid mn
        Just sig -> do
            let (A.MSig _ argTypes retType) = substMSig substMap sig
            return (argTypes,retType)

-- primitive types have no methods other than those of the abstracts they may
-- implement (Eq, Cmp, Hashable)
lookupPrmMethod :: A.Type -> MethodName -> ([A.Type], A.Type)
lookupPrmMethod prm mn =
    let
        prmMethods :: Map MethodName ([A.Type], A.Type)
        prmMethods = Map.fromList [(Name "eq"      , ([prm], A.Bool)),
                                   (Name "lt"      , ([prm], A.Bool)),
                                   (Name "hashCode", ([   ], A.Int ))]
    in fromJust' mn "prmMethods" $ Map.lookup mn prmMethods

-- add variable to (innermost) context
updateVar :: Γ -> VarName -> A.Type -> Either TypeError Γ
-- updateVar _ v A.Null = Left $ "Variable " ++ showid v ++ " declared as Null"
updateVar (inner:outer) v t = if Map.member v inner
  then Left $ "Variable " ++ showid v ++ " already defined in the inner scope"
  else Right (Map.insert v t inner:outer)
updateVar [] v _ = error $ "updateVar: " ++ showid v

-- push new context block
newΔ :: Γ -> Γ
newΔ γ = Map.empty:γ

-- built-in (abstract) definitions
builtInDefs :: [Definition]
builtInDefs = [
    AbsDef (Name "Eq") (TypeVars [Name "T"]) NoExt [
        MSig (Name "eq") [SigArg (TName (Name "T") NoTypes)] Bool
    ],
    AbsDef (Name "Cmp") (TypeVars [Name "T"]) (Extends (Name "Eq") (TypeVars [Name "T"])) [
        MSig (Name "lt") [SigArg (TName (Name "T") NoTypes)] Bool
    ],
    AbsDef (Name "Hashable") (TypeVars [Name "T"]) NoExt [MSig (Name "hashCode") [] Int
    ]]

-- entry point
typecheck :: Prog -> Either TypeError A.Prog
typecheck (Program defs) = do
    
    let defs' = partitionDefs (builtInDefs ++ defs)
        fdefs = fst4 defs'

    -- build global context and add instance methods to class definitions
    (σ, cdefs) <- buildΣ defs'

    -- check class and function definitions
    -- abstract declarations and instance declarations already fully processed
    checkedCDefs <- checkCDefs σ cdefs
    checkedFDefs <- mapM (checkFDef σ) fdefs

    let (_, absInfo, insInfo, supMap, _) = σ

    return $ A.Program checkedFDefs
                       checkedCDefs
                       (toAbsDefs absInfo supMap)
                       (toInsDefs insInfo) -- method implementations not included

-- for each class C, check C's method bodies with respect to C's
-- type parameters and constraints
checkCDefs :: Σ -> [Definition] -> Either TypeError [A.ClassDef]
checkCDefs σ cdefs = forM cdefs $ \def -> case def of
    (ClassDef cname pars_ _ mvdecls) -> do
        -- get relevant info from global context
        let cinfo = fst5 σ
            fldmap = getFieldMap cname cinfo
            (params, θ, _, _) = fromJust' cname "cinfo" $ Map.lookup cname cinfo
            asTypes = map A.TypeVar
            mdecls = filter isMDecl mvdecls
            pars = maybeTVsToList pars_

        -- sanity checks
        unless (length pars == length params) $
            error $ "checkCDefs: parameter lengths "
                    ++ showListWith showid ", " pars
                    ++ showListWith showid ", " params
        unless (pars == params) $
            error $ "checkDefs: order of parameters"
                    ++ showListWith showid ", " pars
                    ++ showListWith showid ", " params

        -- check that a valid init method is defined
        checkInit σ cname
        checkedMDecls <- mapM -- check all methods
            (checkMDecl (σ,θ) (A.Class cname (asTypes params))) mdecls

        return $ A.ClassDef cname pars
                                  (map (uncurry A.TCon) $ Map.toList θ)
                                  (Map.toList fldmap)
                                  checkedMDecls

    _ -> error $ "checkCDefs: not a class def " ++ show def

-- check that given class defines an init method with Null return type
checkInit :: Σ -> CName -> Either TypeError ()
checkInit σ cname = do
    let cinfo = fst5 σ
        methodMap = frth4 $ fromJust' cname "cinfo" $ Map.lookup cname cinfo
        init = Name "init"

    case Map.lookup init methodMap of
        Nothing -> Left $ "No init method provided for class " ++ showid cname
        Just (A.MSig _ _ ret) -> unless (ret == A.Null) $ Left $
            "init method of class " ++ showid cname ++ " has invalid signature.\n" ++
            "Expected Null return type, got " ++ showaty ret ++ " instead."

-- check method body, with its arguments acting as the outermost local context block
checkMDecl :: (Σ,Θ) -> A.Type -> MVDecl -> Either TypeError A.Method
checkMDecl (σ,θ) self mvdecl = case mvdecl of
    MDecl (Methd mn args_ retType (Block stmts)) -> do
        -- convert return and argument types to A.Type
        let args = map (\(Argument t a) -> (a,t)) args_
            (argNames, argTypes) = unzip args
            argATypes = map (fromType σ) argTypes
            retAType = fromType σ retType
            -- context block: map argument names to their types
            args' = zip argNames argATypes
            δ = Map.fromList args'

        -- check method body
        checkedStmts <- case checkStmts (σ,θ,[δ]) (Just self) retAType stmts of
            Left err -> Left $ "In method " ++ showid mn ++ " of class "
                        ++ showid (fromClass self) ++ ":\n" ++ err
            Right (stmts',_) -> return stmts'

        return $ A.Methd mn args' retAType (A.Block checkedStmts)
    VDecl {} -> error $ "checkMDecl: " ++ show mvdecl

-- for each function f, check f's method bodies with respect to C's type parameters
-- and constraints, with f's arguments acting as the outermost local context block
checkFDef :: Σ -> Definition -> Either TypeError A.FunDef
checkFDef σ def = case def of
    (FunDef fname pars_ args_ retType _ (Block stmts)) -> do
        -- get relevant info from global context
        let fsigs = fth5 σ
            args = map (\(Argument t a) -> (a,t)) args_
            (argNames, argTypes) = unzip args
            argATypes = map (fromType σ) argTypes
            retAType = fromType σ retType
            (params, θ, _, _) = fromJust' fname "fsigs" $ Map.lookup fname fsigs
            pars = maybeTVsToList pars_
            -- context block: map argument names to their types
            args' = zip argNames argATypes
            δ = Map.fromList args'
        
        -- sanity checks
        unless (length pars == length params) $
            error $ "checkCDefs: parameter lengths "
                    ++ showListWith showid ", " pars
                    ++ showListWith showid ", " params
        unless (pars == params) $
            error $ "checkDefs: order of parameters"
                    ++ showListWith showid ", " pars
                    ++ showListWith showid ", " params

        -- check function body
        checkedStmts <- case checkStmts (σ,θ,[δ]) Nothing retAType stmts of
            Left err ->
                Left $ "In (top-level) function " ++ showid fname ++ ":\n" ++ err
            Right (stmts', _) ->
                return stmts'

        return $ A.FunDef pars fname
                               args'
                               retAType
                               (map (uncurry A.TCon) $ Map.toList θ)
                               (A.Block checkedStmts)

    _ -> error $ "checkFDef: " ++ show def

-- check list of statements, local context may be updated between checks
checkStmts :: (Σ,Θ,Γ) -> Maybe A.Type -> A.Type -> [Stmt]
           -> Either TypeError ([A.Stmt], Γ)
checkStmts (_,_,γ) _   _ [] = return ([],γ)
checkStmts (σ,θ,γ) self ret (s:ss) = do
    (s', γ1) <- case checkStmt (σ,θ,γ) self ret s of
        Left err -> Left $
            "In statement '" ++ printTree s ++ "'\n" ++ err
        Right sγ' -> return sγ'
    (ss', γ2) <- checkStmts (σ,θ,γ1) self ret ss
    return (s':ss', γ2)

-- check single statement, given contexts, the name of the class (if any) and
-- the return type of the function/method in which this statement appears
checkStmt :: (Σ,Θ,Γ) -> Maybe A.Type -> A.Type -> Stmt -> Either TypeError (A.Stmt, Γ)

checkStmt (σ,θ,γ) self ret (SBlock (Block ss)) = do
    (ss', _) <- checkStmts (σ,θ, newΔ γ) self ret ss -- push new context block
    return (A.SBlock (A.Block ss'), γ) -- given local context not affected

checkStmt (σ,θ,γ) self _ret (SDecl t v maybeInit) = do
    let t' = fromType σ t
    γ' <- updateVar γ v t' -- add mapping v:t to innermost local context block
    e' <- case maybeInit of
        NoInit -> return []
        Init e -> singleton <$> checkExp (σ,θ,γ) self e t' -- ensure t' >= type of e
    return (A.SDecl t' v e', γ')

-- for assignments 'l = r;'
-- check that l is a valid expression (variable, array[idx], classObj.field)
-- and that type of l >= type of r
checkStmt (σ,θ,γ) self _ret (SAssgn l r) = case l of
    EVar v -> do
        t <- lookupVar γ v
        r' <- checkExp (σ,θ,γ) self r t
        return (A.SVarAssgn (A.EVar t v) r', γ)
    EIdx l_ _ -> do
        -- special check for string indexing
        (_,t_) <- inferExp (σ,θ,γ) self l_
        when (t_ == A.Str) $ Left
            "Indexed assignment not supported for Strings (due to immutability)"

        (l',t) <- inferExp (σ,θ,γ) self l
        r' <- checkExp (σ,θ,γ) self r t
        return (A.SArrAssgn l' r', γ)
    EDotF l_ _ -> do
        -- special check for 'length' field of strings and arrays
        (_,t_) <- inferExp (σ,θ,γ) self l_
        unless (isClass t_) $ Left
            "Assignment to special 'length' field of Strings and Arrays not supported"

        (l',t) <- inferExp (σ,θ,γ) self l
        r' <- checkExp (σ,θ,γ) self r t
        return (A.SFldAssgn l' r', γ)
    _ -> Left $ "Illegal assignment statement\n" ++
                "Assignment is supported for variables, class fields, and array elements"


-- check that function return type >= type of returned expression
checkStmt (σ,θ,γ) self ret (SReturn (IsExp e)) = do
    -- when (ret == A.Null) $
    --     Left "Non-Null return statement in Null function"
    e' <- checkExp (σ,θ,γ) self e ret
    return (A.SReturn [e'], γ)

-- check that function return type is Null
checkStmt (_σ,_θ,γ) _self ret (SReturn NoExp) = do
    unless (ret == A.Null) $
        Left "Return statements in non-Null functions must specify a return value"
    return (A.SReturn [], γ)

-- check that condition is Bool and check branch
checkStmt (σ,θ,γ) self ret (SIf e (Block ss)) = do
    e' <- checkExp (σ,θ,γ) self e A.Bool
    (ss', _) <- checkStmts (σ,θ, newΔ γ) self ret ss
    return (A.SIf e' (A.Block ss'), γ)

-- check that condition is Bool and check both branches
checkStmt (σ,θ,γ) self ret (SIfElse e (Block ss1) (Block ss2)) = do
    e' <- checkExp (σ,θ,γ) self e A.Bool
    (ss1', _) <- checkStmts (σ,θ, newΔ γ) self ret ss1
    (ss2', _) <- checkStmts (σ,θ, newΔ γ) self ret ss2
    return (A.SIfElse e' (A.Block ss1') (A.Block ss2'), γ)

-- check that condition is Bool and check loop body
checkStmt (σ,θ,γ) self ret (SWhile e (Block ss)) = do
    e' <- checkExp (σ,θ,γ) self e A.Bool
    (ss', _) <- checkStmts (σ,θ, newΔ γ) self ret ss
    return (A.SWhile e' (A.Block ss'), γ)

-- special case: String
checkStmt (σ,θ,γ) self ret (SFor Chr v e (Block ss)) = do
    (e',t') <- inferExp (σ,θ,γ) self e
    unless (t' `elem` [A.Str, A.Array A.Char]) $ Left $
        "Expected String or Array[Char], got " ++ showaty t' ++ " instead"
    γ' <- updateVar (newΔ γ) v A.Char -- push new block here
    (ss', _) <- checkStmts (σ,θ,γ') self ret ss -- and not here
    return (A.SFor A.Char v e' (A.Block ss'), γ)

-- in statement 'for (t v in e) {...}'
-- check that e has type Array[t]
-- check loop body
checkStmt (σ,θ,γ) self ret (SFor t v e (Block ss)) = do
    let t' = fromType σ t
    e' <- checkExp (σ,θ,γ) self e (A.Array t')
    γ' <- updateVar (newΔ γ) v t' -- push new block here
    (ss', _) <- checkStmts (σ,θ,γ') self ret ss -- and not here
    return (A.SFor t' v e' (A.Block ss'), γ)

-- -- check that only Null expressions are used as statements
-- checkStmt (σ,θ,γ) self _ret (SExp e) = do
--     e' <- checkExp (σ,θ,γ) self e A.Null
--     return (A.SExp e', γ)

checkStmt (σ,θ,γ) self _ret (SExp e) = do

    let isCall :: Exp -> Bool
        isCall (EApp  {}) = True
        isCall (EDotM {}) = True
        isCall  _         = False

    unless (isCall e) $ Left $
        "Invalid use of expression '" ++ printTree e ++ "' as statement\n" ++
        "Only function and method calls can be used as statements"

    (e', t) <- inferExp (σ,θ,γ) self e
    return (A.SExp t e', γ)

-- check that type of given expression is a subtype of or equal to the given type
checkExp :: (Σ,Θ,Γ) -> Maybe A.Type -> Exp -> A.Type -> Either TypeError A.Exp
checkExp (σ,θ,γ) self e t = do
    (e', t') <- inferExp (σ,θ,γ) self e
    unless (isSubtype σ t' t) $ Left $
        "Expression with unexpected type: " ++ printTree e ++
        "\nExpected: " ++ showaty t ++ "\nGot:      " ++ showaty t'

    return e'

-- infer type of given expression, given the contexts
-- and the class this expression appears in (if any)
inferExp :: (Σ,Θ,Γ) -> Maybe A.Type -> Exp -> Either TypeError (A.Exp, A.Type)

inferExp (_σ,_θ,γ) _ (EVar v) = do
    t <- lookupVar γ v
    return (A.EVar t v, t)

inferExp _ _ (ELitInt i) =
    Right (A.ELitInt i, A.Int)

inferExp _ _ (ELitFloat d) =
    Right (A.ELitFloat d, A.Float)

inferExp _ _ ELitTrue =
    Right (A.ELitTrue, A.Bool)

inferExp _ _ ELitFalse =
    Right (A.ELitFalse, A.Bool)

inferExp _ _ (EChar c) =
    Right (A.EChar c, A.Char)

inferExp _ _ (EString s) =
    Right (A.EString s, A.Str)

-- null reference has Null type
inferExp _ _ ENull =
    Right (A.ENull, A.Null)

-- self has the same type as the class it appears in
inferExp _ self ESelf = do
    case self of
        Nothing -> Left "Use of 'self' outside of class method"
        Just c  -> Right (A.ESelf c, c)

-- check that given arguments match f's parameter types
inferExp (σ,θ,γ) self (EApp f ts es) = do
    let ts' = map (fromType σ) $ maybeTypesToList ts
        fsigs = fth5 σ
        (argTypes, retType) = lookupFun fsigs f ts'
    es' <- checkArgs (σ,θ,γ) self f "" es argTypes
    return (A.EApp retType f ts' es', retType)

-- check allocation of new array, string, or class object
inferExp (σ,θ,γ) self (ENew t es) = do
    let t' = fromType σ t
        cinfo = fst5 σ
    case t' of
        A.Class cn ts -> do -- this is basically a check of the application of init
            let init = Name "init"
            (argTypes, _) <- lookupClassMethod cinfo cn ts init
            es' <- checkArgs (σ,θ,γ) self init (showid cn) es argTypes
            return (A.ENewObj t' es', t')
        A.Array _ -> do -- check that an init argument is given
            let largs = length es
            unless (largs == 1) $ Left $
                "Wrong number of arguments in new Array allocation.\nExpected: 1\n"
                ++ "Got:      " ++ show largs
            e' <- checkExp (σ,θ,γ) self (head es) A.Int
            return (A.ENewArr t' e', t')
        A.Str -> do -- check that an Array[Char] argument is given
            let largs = length es
            unless (largs == 1) $ Left $
                "Wrong number of arguments in new String allocation.\nExpected: 1\n"
                ++ "Got:      " ++ show largs
            e' <- checkExp (σ,θ,γ) self (head es) (A.Array A.Char)
            return (A.ENewStr e', t')
        _ -> Left $
                "New object allocation not supported for type " ++ showaty t'
                ++ "\nOnly String, Array, and class types are supported"

-- check that indexing is performed only on arrays or strings
inferExp σθγ self (EIdx e idx) = do
    idx' <- checkExp σθγ self idx A.Int
    (e',t) <- inferExp σθγ self e
    case t of
        A.Array base -> return (A.EIdx base e' idx', base)
        A.Str -> return (A.EIdx A.Char e' idx', A.Char)
        _ -> Left $ "Indexing used for type other than String or Array: " ++ showaty t

-- check field access (class types, array length, string length)
inferExp (σ,θ,γ) self (EDotF e fld) = do
    (e',t) <- inferExp (σ,θ,γ) self e
    case t of
        A.Array _ -> if fld == Name "length"
            then return (A.EArrLen t e', A.Int)
            else Left $ "Invalid Array field: " ++ showid fld ++
                        "\nThe only valid Array field is 'length'"
        A.Str     -> if fld == Name "length"
            then return (A.EStrLen e', A.Int)
            else Left $ "Invalid String field: " ++ showid fld ++
                        "\nThe only valid String field is 'length'"
        A.Class c ts -> do
            let cinfo = fst5 σ
            fldt <- lookupField cinfo c ts fld
            return (A.EFld t e' fld, fldt)
        _ -> Left $ "Field access not supported for type: " ++ showaty t

-- check method call (class methods, abstract methods)
inferExp (σ,θ,γ) self (EDotM e mn es) = do
    (e',t) <- inferExp (σ,θ,γ) self e
    let
        (classInfo, absInfo, _, _, _) = σ
        checkPrimitiveMCall :: [String] -> Either TypeError (A.Exp, A.Type)
        checkPrimitiveMCall mnames = do
            unless (mn `elem` map Name mnames) $
                Left $ "Type " ++ showaty t ++ " has no method named " ++ showid mn
            let (argTypes, retType) = lookupPrmMethod t mn
            es' <- checkArgs (σ,θ,γ) self mn (showaty t) es argTypes
            return (A.EMCall retType t e' mn es', retType)
        
        toAbs :: A.Type -> (AbsName, [A.Type])
        toAbs (A.Abstract an ts) = (an, ts)
        toAbs ty = error $ "toAbs: not an abstract " ++ showaty ty

    case t of
        -- typevars can call methods of abstracts they implement
        -- (according to their constraints)
        A.TypeVar tv -> case Map.lookup tv θ of
            Nothing -> -- this should have been detected already
                error $ "Unbound type variable " ++ showid tv
            Just constraints -> do
                -- collect all abstracts implemented by tv
                -- that contain a method named mn (should be only 1)
                -- abstracts :: [Maybe (AbsName, ([A.Type], A.Type))]
                abstracts <- forM constraints $ \abs -> do
                    let (an,ts) = toAbs abs
                    case lookupAbsMethod absInfo an ts mn of
                        Left _ -> return Nothing
                        Right (argTypes,retType) ->
                            return $ Just (an, (argTypes, retType))
                -- check that there is indeed only one such abstract
                case catMaybes abstracts of
                    [] -> Left $
                        "Type variable " ++ showid tv ++ " implements " ++
                        "no abstracts containing a method named " ++ showid mn
                    [(an,(argTypes,retType))] -> do
                        es' <- checkArgs (σ,θ,γ) self mn (showid an) es argTypes
                        return (A.EMCall retType t e' mn es', retType)
                    more -> Left $
                        "Type variable " ++ showid tv ++ " implements " ++
                        "multiple abstracts containing method " ++ showid mn ++
                        ": " ++ showListWith showid ", " (map fst more)

        -- for abstract and class types, simply lookup method and check arguments
        A.Abstract an ts -> do
            (argTypes, retType) <- lookupAbsMethod absInfo an ts mn
            es' <- checkArgs (σ,θ,γ) self mn (showid an) es argTypes
            return (A.EMCall retType t e' mn es', retType)
        A.Class cn ts -> do
            (argTypes, retType) <- lookupClassMethod classInfo cn ts mn
            es' <- checkArgs (σ,θ,γ) self mn (showid cn) es argTypes
            return (A.EMCall retType t e' mn es', retType)

        -- primitive types that implement built-in abstracts
        A.Int   -> checkPrimitiveMCall ["eq", "lt", "hashCode"]
        A.Float -> checkPrimitiveMCall ["eq", "lt", "hashCode"]
        A.Char  -> checkPrimitiveMCall ["eq", "lt", "hashCode"]
        A.Str   -> checkPrimitiveMCall ["eq", "lt", "hashCode"]
        A.Bool  -> checkPrimitiveMCall ["eq", "hashCode"]

        _ -> Left $ "Type " ++ showaty t ++ " has no method named " ++ showid mn
                    ++ "\n(Array types and Null have no methods)"

-- boolean negation
inferExp σθγ self (ENot e) = do
    e' <- checkExp σθγ self e A.Bool
    return (A.ENot e', A.Bool)

-- numerical negation
inferExp σθγ self (ENeg e) = do
    (e',t) <- inferExp σθγ self e
    unless (t `elem` [A.Int, A.Float]) $ Left $
        "Numerical negation applied to expression of type " ++ showaty t
    return (A.ENeg t e', t)

-- bitwise negation (Int only)
inferExp σθγ self (EBWNot e) = do
    e' <- checkExp σθγ self e A.Int
    return (A.ENot e', A.Int)

-- multiplicative operations between numeric types
inferExp σθγ self e@(EMul e1 op e2) = do
    (e1',t1) <- inferExp σθγ self e1
    (e2',t2) <- inferExp σθγ self e2
    unless (all (`elem` [A.Int, A.Float]) [t1,t2]) $ Left $
        "While checking expression '" ++ printTree e ++
        "'\nMultiplicative operations not supported between " ++
        showaty t1 ++ " and " ++ showaty t2 ++ "\n" ++
        "Left operand (" ++ showaty t1 ++ "): " ++ printTree e1 ++
        "\nRight operand (" ++ showaty t2 ++ "): " ++ printTree e2
    let maxt = if A.Float `elem` [t1,t2] then A.Float else A.Int
    return (A.EMul maxt e1' op e2', maxt)

-- additive operations between numeric types
inferExp σθγ self e@(EAdd e1 op e2) = do
    (e1',t1) <- inferExp σθγ self e1
    (e2',t2) <- inferExp σθγ self e2
    unless (all (`elem` [A.Int, A.Float]) [t1,t2]) $ Left $
        "While checking expression '" ++ printTree e ++
        "'\nAdditive operations not supported between " ++
        showaty t1 ++ " and " ++ showaty t2 ++ "\n" ++
        "Left operand (" ++ showaty t1 ++ "): " ++ printTree e1 ++
        "\nRight operand (" ++ showaty t2 ++ "): " ++ printTree e2
    let maxt = if A.Float `elem` [t1,t2] then A.Float else A.Int
    return (A.EAdd maxt e1' op e2', maxt)

-- comparison operations
-- handle (==, !=) and (<, <=, >, >=) cases separately
inferExp (σ,θ,γ) self (ERel e1 op e2) = do
    (e1',t1) <- inferExp (σ,θ,γ) self e1
    (e2',t2) <- inferExp (σ,θ,γ) self e2
    let retval :: A.Type -> (A.Exp, A.Type)
        retval t = (A.ERel t e1' op e2', A.Bool)
    if op `elem` [EQU,  NE] then
        checkEq  (σ,θ) retval t1 t2 e1 e2
    else
        checkCmp (σ,θ) retval t1 t2 e1 e2


inferExp σθγ self e@(EBWAnd e1 e2) = do
    case checkBinOp σθγ self A.EBWAnd e1 e2 A.Int of
        Right e'int -> return e'int
        Left err -> Left $
            "While checking expression '" ++ printTree e ++ "'\n" ++ err

inferExp σθγ self e@(EBWOr e1 e2) = do
    case checkBinOp σθγ self A.EBWOr e1 e2 A.Int of
        Right e'int -> return e'int
        Left err -> Left $
            "While checking expression '" ++ printTree e ++ "'\n" ++ err

inferExp σθγ self e@(EAnd e1 e2) = do
    case checkBinOp σθγ self A.EAnd e1 e2 A.Bool of
        Right e'bool -> return e'bool
        Left err -> Left $
            "While checking expression '" ++ printTree e ++ "'\n" ++ err

inferExp σθγ self e@(EOr e1 e2) = do
    case checkBinOp σθγ self A.EOr e1 e2 A.Bool of
        Right e'bool -> return e'bool
        Left err -> Left $
            "While checking expression '" ++ printTree e ++ "'\n" ++ err

-- check disjunction and conjunction (both regular and biwise)
checkBinOp :: (Σ,Θ,Γ) -> Maybe A.Type -> (A.Exp -> A.Exp -> A.Exp)
           -> Exp -> Exp -> A.Type -> Either TypeError (A.Exp, A.Type)
checkBinOp σθγ self cons e1 e2 t = do
    e1' <- checkExp σθγ self e1 t
    e2' <- checkExp σθγ self e2 t
    return (cons e1' e2', t)

-- isSubtype _ t1 t2 = True iff t1 <= t2
isSubtype :: Σ -> A.Type -> A.Type -> Bool
isSubtype _ t1 t2 | t1 == t2 = True
isSubtype _ A.Null _ = True -- Null <= t for all types t
isSubtype _ A.Int A.Float = True

-- class C<<cs>> < abstract A<<as>> if
-- C<<ts>> implements B<<us>> and
-- applying the substitution {ts[i] -> cs[i]} to B<<us>>
-- results in an abstract type <= A<<as>>
isSubtype σ (A.Class cn cargs) (A.Abstract an aArgs) =
    let (cinfo, absInfo, insInfo, supMap, _) = σ
        cparams = fst4 $ fromJust' cn "cinfo" $ Map.lookup cn cinfo
        substMap = Map.fromList (zip cparams cargs)
        -- check that aname<<aargs>> is a subtype of absn<<reqArgs>>
        checkInst :: (AbsName, [A.Type]) -> Bool
        checkInst (sup, supArgs) =
            let aArgsInst = map (substAType substMap) supArgs
            in checkAbsHierarchy absInfo supMap sup aArgsInst
                                                  an  aArgs
    in case Map.lookup cn insInfo of
        Nothing -> False -- cn implements no abstracts
        Just cInsMap ->
            any checkInst (Map.toList cInsMap)

-- abstract A1<<ts1>> <= abstract A2<<ts2>> if
-- a) A1 == A2 and ts1 == ts2, or
-- b) A1<<ts>> extends B<<us>> and
-- applying the substitution {ts[i] -> ts1[i]} to B<<us>>
-- results in an abstract type <= A2<<ts2>>
isSubtype σ (A.Abstract sub subArgs) (A.Abstract sup supArgs) =
    let (_, absInfo, _, supMap, _) = σ
    in checkAbsHierarchy absInfo supMap sub subArgs sup supArgs

isSubtype _ _ _ = False

-- check whether subName<<subArgs>> is a subtype of (or equal to) reqName<<reqArgs>>
checkAbsHierarchy :: AbsInfo -> SupMap -> AbsName -> [A.Type]
                  -> AbsName -> [A.Type] -> Bool
checkAbsHierarchy absParams supMap subName subArgs reqName reqArgs =
  let
    go :: AbsName -> [A.Type] -> Bool
    go aname aArgs =
        if aname == reqName then aArgs == reqArgs
        else case Map.lookup aname supMap of
            Nothing -> -- reached the "top", required abstract not found
              False

            Just (supName, supArgs) -> -- found supertype
              let -- recursively check whether it implements reqName<<reqArgs>>
                aparams = fromJust' aname "absParams" $ Map.lookup aname absParams
                substMap = Map.fromList (zip (fst aparams) aArgs)
                -- turn typevars into types before using substAType
                supArgsInst = map (substAType substMap . A.TypeVar) supArgs
              in go supName supArgsInst

    in go subName subArgs

-- check that given arguments match the signature of given method
checkArgs :: (Σ,Θ,Γ) -> Maybe A.Type -> MethodName -> String -> [Exp] -> [A.Type]
          -> Either TypeError [A.Exp]
checkArgs σθγ self mn tn es argTs = do
    let largs = length es
        lpars = length argTs
        msg = if null tn then "Function " ++ showid mn
                         else "Method " ++ showid mn ++ " of type " ++ tn
    unless (largs == lpars) $ Left $
        msg ++ " expects " ++ show lpars ++ " argument(s), but was called with "
        ++ show largs ++ "."
    case zipWithM (checkExp σθγ self) es argTs of
        Right es' -> return es'
        Left err -> Left $
            msg ++ " is called with invalid arguments:\n" ++
            showid mn ++ "(" ++ showListWith printTree "," es ++ ")\n" ++ err


-- check that equality is supported between given types
checkEq :: (Σ,Θ) -> (A.Type -> (A.Exp, A.Type)) -> A.Type -> A.Type
        -> Exp -> Exp -> Either TypeError (A.Exp, A.Type)
checkEq σθ retval t1 t2 e1 e2
    | A.Null `elem` [t1,t2] = return $ retval A.Null
    | all (`elem` [A.Int, A.Float]) [t1,t2] =
        let maxt = if A.Float `elem` [t1,t2] then A.Float else A.Int
        in return $ retval maxt
    | t1 == t2 && all (`elem` [A.Bool, A.Char, A.Str]) [t1,t2]
        = return $ retval t1
    | t1 == t2 && isTName t1 = case checkEqCmpTV σθ retval t1 "Eq" of
        Right cexp -> Right cexp
        Left err -> Left $
            "Equality comparison not supported for type "
            ++ showaty t1 ++ "\n" ++
            "Left operand: " ++ printTree e1 ++
            "\nRight operand: " ++ printTree e2 ++ "\n(" ++ err ++ ")"
    | otherwise = Left $
        "Equality comparison not supported between "
        ++ showaty t1 ++ " and " ++ showaty t2  ++ "\n" ++
        "Left operand (" ++ showaty t1 ++ "): " ++ printTree e1 ++
        "\nRight operand (" ++ showaty t2 ++ "): " ++ printTree e2

-- check that comparison is supported between given types
checkCmp :: (Σ,Θ) -> (A.Type -> (A.Exp, A.Type)) -> A.Type -> A.Type
         -> Exp -> Exp -> Either TypeError (A.Exp, A.Type)
checkCmp σθ retval t1 t2 e1 e2
    | all (`elem` [A.Int, A.Float]) [t1,t2] =
        let maxt = if A.Float `elem` [t1,t2] then A.Float else A.Int
        in return $ retval maxt
    | t1 == t2 && all (`elem` [A.Char, A.Str]) [t1,t2]
        = return $ retval t1
    | t1 == t2 && isTName t1 = case checkEqCmpTV σθ retval t1 "Cmp" of
        Right cexp -> Right cexp
        Left err -> Left $
            "Comparison not supported for type "
            ++ showaty t1 ++ "\n" ++
            "Left operand: " ++ printTree e1 ++
            "\nRight operand: " ++ printTree e2 ++ "\n(" ++ err ++ ")"
    | otherwise = Left $
        "Comparison not supported between "
        ++ showaty t1 ++ " and " ++ showaty t2  ++ "\n" ++
        "Left operand (" ++ showaty t1 ++ "): " ++ printTree e1 ++
        "\nRight operand (" ++ showaty t2 ++ "): " ++ printTree e2

-- check that given type implements absn, where absn is either Eq or Cmp
checkEqCmpTV :: (Σ,Θ) -> (A.Type -> (A.Exp, A.Type)) -> A.Type -> String
             -> Either TypeError (A.Exp, A.Type)
checkEqCmpTV (σ,θ) retval t absn
    | isCA t = do -- class or abstract: use isSubtype directly
        unless (isSubtype σ t $ A.Abstract (Name absn) [t]) $ Left $
            "Type " ++ showaty t ++ " does not implement "
            ++ absn ++ "<<" ++ showaty t ++ ">>"
        return $ retval t
    | isTV t = do -- typevar: use isSubtype on its constraints
        let
            fromTypeVar :: A.Type -> TypeVar
            fromTypeVar (A.TypeVar v) = v
            fromTypeVar t_ = error $ "fromTypeVar: not a typevar " ++ showaty t_
            
            tv = fromTypeVar t 
        case Map.lookup tv θ of -- get tv's constraints
            Nothing -> Left $ "Unbound type variable " ++ showid tv
            Just constraints -> do
                -- check that tv implements absn exactly once
                abstracts <- forM constraints $ \abs -> do
                    if isSubtype σ abs $ A.Abstract (Name absn) [t]
                    then return $ Just abs
                    else return Nothing
                case catMaybes abstracts of
                    [] -> Left $ "Type variable " ++ showid tv ++ " does not " ++
                        "implement " ++ absn ++ "<<" ++ showid tv ++ ">>"
                    [_] -> return $ retval t -- or [abs] -> return $ retval abs?
                    _ -> Left $ "Type variable " ++ showid tv ++ " implements " ++
                                absn ++ " multiple times"
    | otherwise = error $ "checkEqCmpTV: " ++ showaty t
