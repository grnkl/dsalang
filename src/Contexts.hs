module Contexts where

import Utils hiding (isClass)
import DSALang.Abs
import qualified Annotated as A
import qualified Data.Map as Map
import Data.Map (Map)
import Data.List ((\\), intersect)
import Data.Bifunctor (second)
import Prelude hiding (abs)
import Control.Monad (when, unless, forM_, forM, foldM)
import Data.Either (partitionEithers, isRight)
import Print (showty, showMaybeType, showid, showListWith, printTree)

builtInAbsNames :: [AbsName]
builtInAbsNames = [Name "Eq", Name "Cmp", Name "Hashable"]

builtInFNames' :: [FName]
builtInFNames' = [Name "random", Name "floor", Name "ord", Name "chr", Name "range"]


builtInFDefs :: [Definition]
builtInFDefs = [FunDef (Name "random") NoTypeVs [] Float NoTypeConstr (Block []),
                FunDef (Name "floor")  NoTypeVs [Argument Float (Name "f")] Int NoTypeConstr (Block []),
                FunDef (Name "ord")    NoTypeVs [Argument Chr (Name "c")] Int NoTypeConstr (Block []),
                FunDef (Name "chr")    NoTypeVs [Argument Int (Name "i")] Chr NoTypeConstr (Block []),
                FunDef (Name "range")  NoTypeVs [Argument Int (Name "a"), Argument Int (Name "b")] (Array Int) NoTypeConstr (Block [])]

-- builtInFSigs :: FSigs
-- builtInFSigs = Map.fromList [(Name "random", ([], Map.empty, []       , A.Float)),
--                              (Name "floor" , ([], Map.empty, [A.Float], A.Int  )),
--                              (Name "ord"   , ([], Map.empty, [A.Char ], A.Int  )),
--                              (Name "chr"   , ([], Map.empty, [A.Int  ], A.Char ))]

-- build Θ context for given class or function
buildΘ :: Map AbsName [TypeVar] -> (Bool, Name) -> [TypeVar] -> [(TypeVar, [(AbsName, [Type])])]
       -> Either TypeError (Name, Map TypeVar [Type])
buildΘ absParams (isClass, name) tvars constraints =
    let
        -- for error reporting
        def = if isClass then "Class" else "Function"

        -- unbound type variables
        unboundTVs :: [TypeVar]
        unboundTVs = rmDups (map fst constraints) \\ tvars

        -- all constraints on given type variable
        constraintsTV :: TypeVar -> [(AbsName, [Type])]
        constraintsTV tv = concat [ xs | (tv', xs) <- constraints, tv' == tv ]

        -- duplicate constraints on given type variable
        dupConstraintsTV :: TypeVar -> [(TypeVar, AbsName)]
        dupConstraintsTV tv = let anames = map fst $ constraintsTV tv
                              in [(tv, an) | an <- dups anames ]

        -- check that aname<<ts>> matches the arity of aname in the abstract definition
        checkArity :: TypeVar -> (AbsName, [Type]) -> Either [Char] (AbsName, [Type])
        checkArity tv (aname, ts) =
            case Map.lookup aname absParams of
                Nothing ->
                    Left $ showid tv ++ " implements unknown abstract: " ++ showid aname
                Just ps -> do
                    let
                        lts = length ts
                        lps = length ps
                    if lts == lps
                        then Right (aname, ts)
                        else Left $ "Wrong number of type arguments for constraint "
                                    ++ showid aname ++ showMaybeType (Types ts) ++
                                    "\nExpected: " ++ show lps ++
                                    "\nGot:      " ++ show lts

        -- arity check on all constrains on given type variable
        checkConstraintsTV :: TypeVar -> Either TypeError (TypeVar, [Type])
        checkConstraintsTV tv = do
            abs <- mapM (checkArity tv) $ constraintsTV tv
            let as = [TName aname (toMaybeType ts) | (aname, ts) <- abs]
            return (tv, as)
    in do

        unless (null unboundTVs) $
            Left $ def ++ " " ++ showid name ++
                   " contains constraints on unbound type variables: " ++
                   showListWith showid ", " unboundTVs

        case concatMap dupConstraintsTV tvars of
            [] -> do -- no duplicate constraints; check arity and produce θ
                θ <- Map.fromList <$> mapM checkConstraintsTV tvars
                return (name, θ)

            dupCs ->
                Left $ "The following type constraints appear more than once:\n" ++
                       showListWith (\(tv, aname) ->
                                    showid tv ++ " implements " ++ showid aname)
                                    "\n"
                                    dupCs

-- check whether subName<<subArgs>> is a subtype of (or equal to) reqName<<reqArgs>>
checkAbsHierarchy :: Map AbsName [TypeVar] -> SupMap -> AbsName -> [Type]
                  -> AbsName -> [Type] -> Either TypeError ()
checkAbsHierarchy absParams supMap subName subArgs reqName reqArgs =
  let
    go :: AbsName -> [Type] -> Either TypeError ()
    go aname aArgs
      | aname == reqName =
          unless (aArgs == reqArgs) $
            Left $ -- found required abstract name, but arguments don't match
              "Type argument mismatch when instantiating abstract " ++
              showid aname ++ "\nExpected: " ++ showListWith showty ", " reqArgs
              ++ "\nGot:      " ++ showListWith showty ", " aArgs

      | otherwise =
          case Map.lookup aname supMap of
            Nothing -> -- reached the "top", required abstract not found
              Left $
                "Abstract " ++ showid subName ++
                " does not implement abstract " ++ showid reqName

            Just (supName, supArgs) -> -- found supertype
              let -- recursively check whether it implements reqName<<reqArgs>>
                aparams = fromJust' aname "absParams" $ Map.lookup aname absParams
                substMap = Map.fromList (zip aparams aArgs)
                -- turn typevars into types before using substType
                supArgsInst = map (substType substMap . (`TName` NoTypes)) supArgs
              in go supName supArgsInst

    in go subName subArgs

-- primitive types satisfy specific constraints 
validPrimConstraint :: Type -> AbsName -> MaybeTypes -> Bool
validPrimConstraint prm aname absArgs =
    aname `elem ` (builtInAbsNames \\ [Name "Cmp" | prm == Bool])
    && absArgs == Types [prm]

-- check whether type argument satisfies required constraints
checkTArg :: Name -> Map AbsName [TypeVar] -> Map CName [TypeVar]
          -> Map CName (Map TypeVar [Type]) -> [TypeVar] -> Map TypeVar [Type]
          -> Map CName (Map AbsName [Type]) -> SupMap
          -> [(Type, Type)] -> (Type, [Type]) -> Either TypeError ()
checkTArg name absParams cParams cθ params constraints insMap supMap visited (arg, constrs) =
    forM_ constrs $ \constr -> do

    -- forbid non-terminating recursive constraints
    when ((arg, constr) `elem` visited) $ Left $
        "Cyclic constraint: " ++ showty arg ++ " implements " ++ showty constr
    let visited' = (arg, constr) : visited

    case constr of
        (TName absn ts) ->
            case Map.lookup absn absParams of -- is this check redundant?
                Nothing -> error $ "Invalid constraint form: " ++ showid absn ++
                                  " is not an abstract"
                Just aparams ->
                    let targs = maybeTypesToList ts
                        lpar = length aparams
                        larg = length targs
                    in if lpar == larg -- check arity (redundant check?)
                        then case mapM_ -- check type arguments of abstract
                            (checkType absParams cParams cθ params constraints insMap supMap visited')
                            targs of
                                Left err -> Left $
                                    "While checking the validity of type arguments of constraint "
                                    ++ showty constr ++ ":\n" ++ err
                                Right () -> return ()
                        else error $ "Abstract " ++ showid absn ++
                            "instantiated with wrong number of arguments\nExpected: "
                            ++ show lpar ++ "\nGot:      " ++ show larg

        -- this is a syntax error, the parser has already rejected it
        _ -> error $ "Invalid constraint form: " ++ show constr

    case (arg, constr) of
        (TName tname ts, TName absn reqts)
            | Map.member tname constraints -> -- tname is a typevar
                case Map.lookup tname constraints of
                    -- tvar not in scope (but we already know Map.member tname constraints)
                    Nothing -> error $ "Type variable " ++ showid tname ++
                                " has no constraints but needs to implement "
                                ++ show absn
                    -- constraints on tvar must contain constr (or a subtype of constr)
                    Just cs ->  let containsConstr (TName cn cargs) =
                                        checkAbsHierarchy absParams supMap cn   (maybeTypesToList cargs)
                                                                           absn (maybeTypesToList reqts)
                                    containsConstr c = Left $ "Invalid constraint form: " ++ showty c
                                in unless (any (isRight . containsConstr) cs) $
                                Left $ "Type variable " ++ showid tname
                                ++ " does not implement constraint " ++ showty constr

            | Map.member tname absParams -> -- tname is an abstract a
                let
                    aname   = tname
                    aArgs   = maybeTypesToList ts
                    reqArgs = maybeTypesToList reqts
                -- check that aname<<aargs>> is a subtype of abs<<reqArgs>>
                in case checkAbsHierarchy absParams supMap aname aArgs absn reqArgs of
                    Left err -> Left $
                        "While checking if " ++ showty arg ++ " is a subtype of "
                        ++ showty constr ++ ":\n" ++ err
                    Right () -> return () 

            | Map.member tname cParams -> -- tname is a class c
                let
                    cname = tname
                    cargs = maybeTypesToList ts
                    reqArgs = maybeTypesToList reqts

                    -- θ = fromJust' cname "cθ" $ Map.lookup cname cθ
                    -- cparams = Map.keys θ
                    cparams = fromJust' cname "cParams" $ Map.lookup cname cParams
                    substMap = Map.fromList (zip cparams cargs)

                    -- check that aname<<aargs>> is a subtype of absn<<reqArgs>>
                    checkInst :: (AbsName, [Type]) -> Either TypeError ()
                    checkInst (aname, aArgs) =
                        let aArgsInst = map (substType substMap) aArgs
                        in checkAbsHierarchy absParams supMap aname aArgsInst
                                                              absn  reqArgs

                in case Map.lookup cname insMap of -- abstracts that c implements
                    Nothing -> Left $ -- no abstracts
                        "Class " ++ showid cname ++ " implements no abstracts" ++
                        " so it cannot be a subtype of " ++ showty constr ++
                        ", required by " ++ showid name

                    Just cInsMap -> do -- abstracts with their type args
                        unless (any (isRight . checkInst) (Map.toList cInsMap)) $
                            Left $ -- no abstract is a subtype of absn<<reqArgs>>
                                "Class " ++ showid cname ++
                                " does not implement " ++ showty constr ++
                                " required by " ++ showid name

            | otherwise -> -- unknown tname, unexpected error
                error $ "Type " ++ showty arg ++ " cannot satisfy constraint "
                        ++ showty constr

        (Null, TName _ _) ->
            Left $ "Null cannot satisfy constraint " ++ showty constr
                ++ "\n(Null implements no abstracts)"
        (Array _, TName _ _) ->
            Left $ showty arg ++ " cannot satisfy constraint " ++ showty constr
                ++ "\n(Array types implement no abstracts)"

        (prm, TName absn ts) -> -- primitive type; check validity of constraint
            unless (validPrimConstraint prm absn ts) $ Left $
                "Type " ++ show prm ++ " cannot satisfy constraint " ++ showty constr

         -- if constr is not an abstract, it should have been reported by now
        (_,_) -> error $ "Invalid constraint form " ++ show constr


-- check that given type is valid and convert to A.Type
-- cases Int, Float, etc. are trivial
-- for classes, check arity and whether class constraints are satisfied
-- for abstracts, just check arity
-- for type variables, check if they are in scope
checkType :: Map AbsName [TypeVar] -> Map CName [TypeVar]
            -> Map CName (Map TypeVar [Type]) -> [TypeVar] -> Map TypeVar [Type]
            -> Map CName (Map AbsName [Type]) -> SupMap
            -> [(Type, Type)] -> Type -> Either TypeError A.Type
checkType absParams cParams cθ params constraints insMap supMap vst ty =  case ty of
    Int   -> Right A.Int
    Float -> Right A.Float
    Null  -> Right A.Null
    Bool  -> Right A.Bool
    Chr   -> Right A.Char
    Str   -> Right A.Str
    Array t -> do -- check base type
        -- when (t == Null) $
        --     Left "Null is not a valid array base type"
        t' <- case checkType absParams cParams cθ params constraints insMap supMap vst t of
                Left err -> Left $
                    "While checking array base type " ++ showty t ++ ":\n" ++ err
                Right t_ -> return t_
        return $ A.Array t'
    TName name ts -> do
        -- ty should be an abstract, a class, or a typevar
        let absParamsArgs = Map.lookup name absParams
            cθArgs = Map.lookup name cθ
            isTVar = Map.member name constraints
        case (absParamsArgs, cθArgs, isTVar) of
            (Just params', _, _) -> do -- ty is an abstract
                let targs = maybeTypesToList ts
                    larg  = length targs
                    lpar  = length params'
                 -- check type arguments
                types <- case mapM
                        (checkType absParams cParams cθ params constraints insMap supMap vst)
                         targs of
                            Left err -> Left $
                                "While checking the validity of type arguments of abstract "
                                ++ showty ty ++ ":\n" ++ err
                            Right types_ -> return types_
                if larg == lpar -- check arity
                    then return $ A.Abstract name types
                    else Left $ "Wrong number of type arguments for abstract " ++
                                showty ty ++ "\nExpected: " ++ show lpar ++
                                "\nGot:      " ++ show larg

            (_, Just cConstrs, _) -> do -- ty is a class
                -- let tvs   = Map.keys cConstrs
                let tvs   = fromJust' name "cParams" $ Map.lookup name cParams
                    targs = maybeTypesToList ts
                    larg  = length targs
                    lpar  = length tvs

                    -- build mapping from class type parameters to type arguments
                    substMap = Map.fromList $ zip tvs targs

                    -- substitute type variables occurring in a Type using substMap
                    -- and produce mapping of each type arg to its constraints
                    argConstraints :: [(Type, [Type])]
                    argConstraints = [ let absList = fromJust' tv "cConstrs" $
                                                   Map.lookup tv cConstrs
                                           constrs = map (substType substMap) absList
                                       in (arg, constrs)
                                     | (tv, arg) <- zip tvs targs ]

                if larg == lpar -- check arity
                    then do
                        -- check that type arguments are valid types
                        types <-
                            case mapM
                            (checkType absParams cParams cθ params constraints insMap supMap vst)
                            targs of
                                Left err -> Left $
                                    "While checking the validity of type arguments of class "
                                    ++ showty ty ++ ":\n" ++ err
                                Right types_ -> return types_

                        -- check that type arguments satisfy ty's constraints
                        case mapM_
                            (checkTArg name absParams cParams cθ params constraints insMap supMap vst)
                            argConstraints of
                            Left err -> Left $
                                "While checking if the type arguments of class " ++ showty ty ++
                                " satisfy " ++ showid name ++ "'s constraints:\n" ++ err
                            Right () -> return ()

                        return $ A.Class name types

                    else Left $ "Wrong number of type arguments for class " ++
                                showid name ++ "\nExpected: " ++ show lpar ++
                                "\nGot:      " ++ show larg

            (_, _, True) -> -- ty is a typevar (in scope)
                Right $ A.TypeVar name

            _ -> Left $ "Unknown type: " ++ showid name

-- detect cyclic inheritance and order abstracts
checkCyclicInheritance :: [Definition]
                       -> [AbsName]
                       -> Either TypeError
                                ([(AbsName, (AbsName, [TypeVar]))], [AbsName])
checkCyclicInheritance absDefs absNames = do
    let
        (absPairs, absNoExt) = partitionEithers $ map toPair absDefs
        supMapNoParams :: Map AbsName AbsName
        supMapNoParams = Map.fromList (map (second fst) absPairs)

    -- detect undefined supertypes
    forM_ absPairs $ \(sub,(sup, _)) ->
        unless (sup `elem` absNames) $
            Left $ "Abstract " ++ showid sub ++
                   " extends undefined abstract " ++ showid sup

    case cycleCheck supMapNoParams of
        Just aname ->
            Left $ "Detected cyclic abstract inheritance involving " ++ showid aname
        Nothing ->
            return ()
    let
        ts = topSort supMapNoParams
        -- abstract with no supertypes go first, then follow topological order
        absOrdered :: [AbsName]
        absOrdered = filter (`notElem` ts) absNoExt ++ ts

    return (absPairs, absOrdered)

-- check for duplicate class fields and methods in class definition bodies
checkDupFieldsMethods :: [(CName,
                            ([TypeVar],
                             [(TypeVar, [(AbsName, [Type])])],
                             [(FieldName, Type)],
                             [(MethodName, MethodSig)])
                         )] -> Either TypeError ()
checkDupFieldsMethods cList = do
    let
        fields = map (\(c,(_,_,flds,_)) -> (c,flds)) cList
        msigs  = map (\(c,(_,_,_,sigs)) -> (c,sigs)) cList

    -- duplicate fields
    forM_ fields $ \(c,flds) -> do
        let
            dupFlds = dups $ map fst flds
            fldList = showListWith showid ", " dupFlds
        unless (null dupFlds) $ do
            Left $ "The following fields in class " ++ showid c ++
                   " are declared more than once: " ++ fldList

    -- duplicate methods
    forM_ msigs $ \(c,sigs) -> do
        let
            dupMs = dups $ map fst sigs
            mList = showListWith showid ", " dupMs
        unless (null dupMs) $ do
            Left $ "The following methods in class " ++ showid c ++
                   " are defined more than once: " ++ mList

-- check for duplicate type parameters in abstract, class, and function definitions
-- and for shadowing of class and abstract types by type parameters
checkTypeParams ::
    [(FName,   ([TypeVar], constrs, args, ret))] ->
    [(CName,   ([TypeVar], constrs, flds, msigs))] ->
    [(AbsName, ([TypeVar], msigs))] ->
    [CName] -> [AbsName] ->
    Either TypeError (Map AbsName [TypeVar], Map CName [TypeVar], Map FName [TypeVar])
checkTypeParams fList cList absList classNames absNames = do
    -- check for duplicate type parameters in abstract definitions
    absParams_ <- forM absList $ \(aname, (pars, _)) -> do
        let dupParams = dups pars
        unless (null dupParams) $ Left $
            "Duplicate type parameters in definition of abstract type " ++ showid aname
            ++ ": " ++ showListWith showid ", " dupParams

        forM_ pars $ \par -> do
            let shadowsC = par `elem` classNames
                shadowsA = par `elem` absNames
                shadowed = if shadowsC then "class" else "abstract"
            when (shadowsC || shadowsA) $ Left $
                "In definition of abstract type " ++ showid aname ++ ":\n" ++
                "Type variable " ++ showid par ++ " shadows the " ++ shadowed ++
                " type " ++ showid par
        
        return (aname, pars)

    let absParams = Map.fromList absParams_

    -- check for duplicate type parameters in class definitions
    cParams_ <- forM cList $ \(cname, (pars, _, _, _)) -> do
        let dupParams = dups pars
        unless (null dupParams) $ Left $
            "Duplicate type parameters in definition of class " ++ showid cname
            ++ ": " ++ showListWith showid ", " dupParams
        
        forM_ pars $ \par -> do
            let shadowsC = par `elem` classNames
                shadowsA = par `elem` absNames
                shadowed = if shadowsC then "class" else "abstract"
            when (shadowsC || shadowsA) $ Left $
                "In definition of class " ++ showid cname ++ ":\n" ++
                "Type variable " ++ showid par ++ " shadows the " ++ shadowed ++
                " type " ++ showid par
        
        return (cname, pars)

    let cParams = Map.fromList cParams_

    -- check for duplicate type parameters in function definitions
    fParams_ <- forM fList $ \(fname, (pars, _, _, _)) -> do
        let dupParams = dups pars
        unless (null dupParams) $ Left $
            "Duplicate type parameters in definition of function " ++ showid fname
            ++ ": " ++ showListWith showid ", " dupParams
        
        forM_ pars $ \par -> do
            let shadowsC = par `elem` classNames
                shadowsA = par `elem` absNames
                shadowed = if shadowsC then "class" else "abstract"
            when (shadowsC || shadowsA) $ Left $
                "In definition of function " ++ showid fname ++ ":\n" ++
                "Type variable " ++ showid par ++ " shadows the " ++ shadowed ++
                " type " ++ showid par
        
        return (fname, pars)
    
    let fParams = Map.fromList fParams_

    return (absParams, cParams, fParams)

-- for each abstract definition "abstract Sub<<tvs>> extends Sup<<ts>>":
-- - check that length(ts) matches the arity in Sup's definition
-- - check that ts contains no unbound type variables
checkExtensions :: [(AbsName, (AbsName, [TypeVar]))]
                -> Map AbsName [TypeVar]
                -> Either TypeError SupMap
checkExtensions absPairs absParams = do

    forM_ absPairs $ \(sub, (sup, targs)) -> do
        let subParams = fromJust' sub "absParams" $ Map.lookup sub absParams
                        -- successful lookup guaranteed (by construction of map)
            supParams = fromJust' sup "absParams" $ Map.lookup sup absParams
                        -- successful lookup guaranteed (by previous check)
            lpar = length supParams
            larg = length targs
            unboundTVs = rmDups targs \\ subParams
        unless (lpar == larg) $
            Left $ "Abstract " ++ showid sub ++ " extends abstract " ++ showid sup ++
                   " with wrong number of type parameters\nExpected: " ++ show lpar ++
                   "\nGot:      " ++ show larg
        unless (null unboundTVs) $
            Left $ "Abstract " ++ showid sub ++ " extends abstract " ++ showid sup ++
                   " with invalid type parameters\nType variables not in scope: " ++
                   showListWith showid ", " unboundTVs

    let
        supMap :: SupMap
        supMap = Map.fromList absPairs

    return supMap

-- build constraint maps for classes and functions
buildΘs :: [(CName, ([TypeVar], [(TypeVar, [(AbsName, [Type])])],
                [(FieldName, Type)], [(MethodName, MethodSig)]))]
        
        -> [(FName, ([TypeVar], [(TypeVar, [(AbsName, [Type])])],
                [(Type, Name)], Type))]
        
        -> Map AbsName [TypeVar]
        -> Either TypeError (Map CName (Map TypeVar [Type]),
                             Map FName (Map TypeVar [Type]))
buildΘs cList fList absParams = do

    cθList <- forM cList $ \(c, (tvars, constraints, _, _)) ->
        case buildΘ absParams (True, c) tvars constraints of
            Left err -> Left $
                "While checking the validity of constraints in class "
                ++ showid c ++ ":\n" ++ err
            Right cθ_ -> return cθ_

    fθList <- forM fList $ \(f, (tvars, constraints, _, _)) ->
        case buildΘ absParams (False, f) tvars constraints of
            Left err -> Left $
                "While checking the validity of constraints in function "
                ++ showid f ++ ":\n" ++ err
            Right fθ_ -> return fθ_

    let
        cθ, fθ :: Map Name (Map TypeVar [Type])
        cθ = Map.fromList cθList
        fθ = Map.fromList fθList

    return (cθ, fθ)


-- check abstract method signatures converting Type to A.Type
checkAbsInfo :: [(AbsName, ([TypeVar], [(MethodName, MethodSig)]))]
             -> Map AbsName [TypeVar]
             -> Map CName [TypeVar]
             -> Map CName (Map TypeVar [Type])
             -> Map CName (Map AbsName [Type])
             -> SupMap
             -> Either TypeError [(AbsName, ([TypeVar], Map MethodName A.MethodSig))]
checkAbsInfo absList absParams cParams cθ insMap supMap =
    forM absList $ \(absn, (tvars, msigs)) -> do

        let -- abstract definitions have no constraints
            -- this map is needed to store type parameters
            constraints :: Map TypeVar [Type]
            constraints = Map.fromList [(tv, []) | tv <- tvars]

        -- check duplicate method names inside abstract definition body
        let dupMs = dups $ map fst msigs
        unless (null dupMs) $
            Left $ "Abstract " ++ showid absn ++
                   " defines the following methods more than once: " ++
                   showListWith showid ", " dupMs

        -- check and convert absn's methods
        -- newMthds :: [(MethodName, A.MethodSig)]
        newMthds <- forM msigs $ \(mn, MSig _ sigArgs ret) -> do

            -- -- check Null arguments
            -- forM_ sigArgs $ \(SigArg t) ->
            --     when (t == Null) $
            --         Left $ "Method " ++ showid mn ++
            --                " of abstract " ++ showid absn ++
            --                " has argument of type Null"

            -- check and convert argument types
            -- argTypes :: [A.Type]
            argATypes <- forM sigArgs $ \(SigArg t) ->
                case checkType absParams cParams cθ tvars constraints insMap supMap [] t of
                    Left err ->
                        Left $ "While checking the validity of argument types in method " ++
                               showid mn ++ " of abstract " ++
                               showid absn ++ ":\n" ++ err
                    Right at -> Right at

            -- check and convert return type
            -- retAType :: A.Type
            retAType <-
                case checkType absParams cParams cθ tvars constraints insMap supMap [] ret of
                    Left err ->
                        Left $ "While checking the return type of method " ++
                               showid mn ++ " of abstract " ++
                               showid absn ++ ":\n" ++ err
                    Right rt -> Right rt

            return (mn, A.MSig mn argATypes retAType)

        return (absn, (tvars, Map.fromList newMthds))

addInheritedMethods
    :: [(AbsName, ([TypeVar], MethodMap))]                
    -> [AbsName]
    -> Map AbsName (AbsName, [Name])
    -> Either TypeError [(AbsName, ([TypeVar], Map MethodName A.MethodSig))]
addInheritedMethods absInfoChecked absOrdered supMap = do
    let
        -- initial map (before the supertypes' method signatures are added)
        absBaseMap :: Map AbsName ([TypeVar], MethodMap)
        absBaseMap = Map.fromList absInfoChecked

        foldM' :: [AbsName]
            -> [(AbsName, ([TypeVar], Map MethodName A.MethodSig))]
            -> ([(AbsName, ([TypeVar], Map MethodName A.MethodSig))]
                -> AbsName
                -> Either
                    TypeError
                    [(AbsName, ([TypeVar], Map MethodName A.MethodSig))])
            -> Either
                TypeError
                [(AbsName, ([TypeVar], Map MethodName A.MethodSig))]
        foldM' a b c = foldM c b a

    -- use ordered abstract list to add supertypes' method signatures
    foldM' absOrdered [] $ \acc aname -> do

        let (tvars, baseMap) =
                fromJust' aname "absBaseMap" $ Map.lookup aname absBaseMap

        -- build method map containing inherited methods
        -- inheritedMap :: Map MethodName A.MethodSig
        inheritedMap <-
            case Map.lookup aname supMap of
                Nothing -> return Map.empty -- no supertypes, so no inherited methods
                Just (sup, targs) -> do

                    -- get supertype's (complete) methodmap
                    let (supParams, supMethods) =
                            fromJust' sup "(Map.fromList acc)" $
                                Map.lookup sup (Map.fromList acc)

                    -- map sup's typevars to type arguments
                    -- we have checked that supParams contains no duplicates
                    let substMap = Map.fromList
                                    [ (tpar, A.TypeVar targ)
                                    | (tpar, targ) <- zip supParams targs]

                    -- substitute using substMap
                    -- return Map MethodName A.MethodSig
                    return $ Map.map (substMSig substMap) supMethods

        -- check that no inherited methods are redefined in abstract definition
        -- and combine base and inherited maps
        let dupMethods = Map.keys baseMap `intersect` Map.keys inheritedMap

        unless (null dupMethods) $
            Left $ "The following methods in abstract " ++ showid aname ++
                   " were already defined in its supertype hierarchy: " ++
                   showListWith showid ", " dupMethods

        let completeMap :: Map MethodName A.MethodSig
            completeMap = Map.union inheritedMap baseMap

        return $ acc ++ [(aname, (tvars, completeMap))]

-- check field types and method signatures in each class definition
checkFieldsMSigs :: [(CName,
                        ([TypeVar],
                         [(TypeVar, [(AbsName, [Type])])],
                         [(FieldName, Type)],
                         [(MethodName, MethodSig)]))]
                 -> Map AbsName [TypeVar]
                 -> Map CName [TypeVar]
                 -> Map CName (Map TypeVar [Type])
                 -> Map CName (Map AbsName [Type])
                 -> SupMap
                 -> Either TypeError [(CName, ([TypeVar], FieldMap, MethodMap))]
checkFieldsMSigs cList absParams cParams cθ insMap supMap =
    forM cList $ \(c, (pars, _, flds, mthds)) -> do

        let constraints = fromJust' c "cθ" $ Map.lookup c cθ

        -- check fields and build FieldMap
        checkedFields <- forM flds $ \(fldn, fldt) -> do
            -- when (fldt == Null) $
            --     Left $ "Field " ++ showid fldn ++ " of class " ++ showid c ++
            --            " declared as Null"
            case checkType absParams cParams cθ pars constraints insMap supMap [] fldt of
                Left err ->
                    Left $ "In declaration of field " ++ showid fldn ++ " of class "
                        ++ showid c ++ ":\n" ++ err
                Right fldat -> Right (fldn, fldat)

        let fldMap :: FieldMap
            fldMap = Map.fromList checkedFields

        -- check methods and build MethodMap
        checkedMethods <- forM mthds $ \(mname, MSig _ sargs ret) -> do

            let argTypes = map (\(SigArg t) -> t) sargs

            argATypes <- forM argTypes $ \t -> do
                -- when (t == Null) $
                --     Left $ "Method " ++ showid mname ++ " of class " ++ showid c ++
                --             " has an argument of type Null"
                case checkType absParams cParams cθ pars constraints insMap supMap [] t of
                    Left err -> Left $ "While checking the validity of argument types in method " ++
                        showid mname ++ " of class " ++ showid c ++ ":\n" ++ err
                    Right at -> return at

            retAType <- do
                case checkType absParams cParams cθ pars constraints insMap supMap [] ret of
                    Left err -> Left $ "While checking the return type of method " ++
                        showid mname ++ " of class " ++ showid c ++ ":\n" ++ err
                    Right rt -> return rt

            let amsig :: A.MethodSig
                amsig = A.MSig mname argATypes retAType
            return (mname, amsig)

        let mMap :: MethodMap
            mMap = Map.fromList checkedMethods
        return (c, (pars, fldMap, mMap))

checkInstanceDecls :: [(CName, (AbsName, [Type], [Method], [MethodSig]))]
                   -> [(CName, ([TypeVar], FieldMap, MethodMap))]
                   -> Map AbsName [TypeVar]
                   -> Map CName [TypeVar]
                   -> Map CName (Map TypeVar [Type])
                   -> Map CName (Map AbsName [Type])
                   -> SupMap
                   -> AbsInfo
                   -> Either TypeError
                            [(CName, (AbsName, [A.Type], [Method], [A.MethodSig]))]
checkInstanceDecls
    insMthdList classInfoChecked absParams cParams cθ insMap supMap absInfo = do
    
    insChecked <- forM insMthdList $ \(cname, (absname, targs, methods, msigs)) -> do

        -- check duplicate method names inside current instance declaration
        let mnames = [ m | MSig m _ _ <- msigs ]
            dupM = dups mnames
        unless (null dupM) $
            Left $ "Instance " ++ showid cname ++ " of " ++ showid absname ++
                " defines duplicate methods: " ++
                showListWith showid ", " dupM

        -- check if class definition body redefines some instance method  
        let classMethods :: MethodMap
            classMethods = thd3 $ fromJust' cname "classInfoChecked" $
                                    lookup cname classInfoChecked
            classMethodNames = Map.keys classMethods
            absMethodNames   = map (\(MSig m _ _) -> m) msigs
            dupCAMs          = classMethodNames `intersect` absMethodNames

        unless (null dupCAMs) $
            Left $
                "The following method(s) defined in class " ++ showid cname ++
                " are also defined in abstract " ++ showid absname ++
                " (or its supertype hierarchy): " ++
                showListWith showid ", " dupCAMs

        -- map of class constraints already built/checked
        let constraints = fromJust' cname "cθ" $ Map.lookup cname cθ
            params = fromJust' cname "cParams" $ Map.lookup cname cParams

        -- check and convert type arguments of abstract instantiation
        -- targs' :: [A.Type]
        targs' <- forM targs $ \t ->
            case checkType absParams cParams cθ params constraints insMap supMap [] t of
                Left err -> Left $
                    "In instance " ++ showid cname ++ " of " ++ showid absname
                    ++ ":\nWhile checking the type arguments of " ++
                    showty (TName absname (toMaybeType targs)) ++ ":\n" ++ err
                Right at -> Right at

        -- check and convert method signatures
        -- msigsChecked :: [A.MethodSig]
        msigsChecked <- forM msigs $ \(MSig mname sigargs ret) -> do

            -- -- forbid Null arguments (redundant)
            -- forM_ sigargs $ \(SigArg t) ->
            --     when (t == Null) $
            --         Left $ "Method " ++ showid mname ++
            --             " in instance " ++ showid cname ++
            --             " of " ++ showid absname ++
            --             " has argument of type Null"
            -- argATypes :: [A.Type]
            argATypes <- forM sigargs $ \(SigArg t) ->
                case checkType absParams cParams cθ params constraints insMap supMap [] t of
                    Left err -> Left $
                        "In instance " ++ showid cname ++ " of " ++ showid absname ++
                        ":\nWhile checking the validity of argument types in method "
                        ++ showid mname ++ ":\n" ++ err
                    Right at -> Right at
            -- retAType :: A.Type
            retAType <-
                case checkType absParams cParams cθ params constraints insMap supMap [] ret of
                    Left err -> Left $
                        "In instance " ++ showid cname ++ " of " ++ showid absname ++
                        ":\nWhile checking the validity of the return type in method "
                        ++ showid mname ++ ":\n" ++ err
                    Right rt -> Right rt

            return (A.MSig mname argATypes retAType)

        return (cname, (absname, targs', methods, msigsChecked))

    -- check methods in each instance declaration
    forM_ insChecked $ \(cname, (absname, targs, _, msigs)) -> do

        let (tpars, absMethodMap) =
                fromJust' absname "absInfo" $ Map.lookup absname absInfo
            lpars = length tpars
            largs = length targs

        -- check for arity mismatch in abstract instantiation
        unless (lpars == largs) $
            Left $ "In instance " ++ showid cname ++ " of " ++ showid absname ++
                ":\nWrong number of type arguments for abstract " ++ showid absname ++
                "\nExpected: " ++ show lpars ++ "\nGot:      " ++ show largs

        -- instantiate absname's methodsigs with targs
        let substMap = Map.fromList (zip tpars targs)
            absMethodInst = Map.map (substMSig substMap) absMethodMap
            instMethodList = [(m, s) | s@(A.MSig m _ _) <- msigs]
            instMethodNames = map fst instMethodList

        -- check for missing methods
        let missing = Map.keys absMethodInst \\ instMethodNames
        unless (null missing) $
            Left $ "In instance " ++ showid cname ++ " of " ++ showid absname ++
                ":\nMissing implementations for the following methods: " ++
                showListWith showid ", " missing

        -- check for extra methods in instance declaration body
        let extra = instMethodNames \\ Map.keys absMethodInst
        unless (null extra) $
            Left $ "Instance " ++ showid cname ++
                " of " ++ showid absname ++
                " defines extra methods: " ++
                showListWith showid ", " extra

        -- check for signature mismatch
        forM_ instMethodList $ \(mname, msig) -> do
            let msigInst :: A.MethodSig
                msigInst = fromJust' mname "absMethodInst" $
                            Map.lookup mname absMethodInst
            unless (msig == msigInst) $ Left $
                "In instance " ++ showid cname ++ " of " ++ showid absname ++
                ":\nSignature mismatch for method " ++ showid mname ++ "\nExpected: "
                ++ showMSig msigInst ++ "\nGot:      " ++ showMSig msig

    -- group all instance method signatures
    let allInsMethods :: [(CName, [(AbsName, [A.MethodSig])])]
        allInsMethods = Map.toList $ Map.fromListWith (++)
                            [ (cname, [(aname, msigs)])
                            | (cname, (aname, _, _, msigs)) <- insChecked]

    -- check that no method is defined in more than one abstract
    -- implemented by the same class
    forM_ allInsMethods $ \(cname, absMSigs) -> do

        let allMethods :: [MethodName]
            allMethods = [ m | (_, msigs) <- absMSigs, A.MSig m _ _ <- msigs]

            dupMs = dups allMethods

        unless (null dupMs) $
            Left $ "Class " ++ showid cname ++
                " implements multiple abstracts defining method(s): " ++
                showListWith showid ", " dupMs

    return insChecked

-- check and convert function signatures
checkFSigs :: [(FName, ([TypeVar], [(TypeVar, [(AbsName, [Type])])], [(Type, Name)], Type))]
           -> Map FName (Map TypeVar [Type])
           -> Map AbsName [TypeVar]
           -> Map CName [TypeVar]
           -> Map CName (Map TypeVar [Type])
           -> Map CName (Map AbsName [Type])
           -> SupMap
           -> Either TypeError [(FName, ([TypeVar], [A.Type], A.Type))]
checkFSigs fList fθ absParams cParams cθ insMap supMap =
    forM fList $ \(f, (pars, _, args, ret)) -> do

        let constraints = fromJust' f "fθ" $ Map.lookup f fθ
            (argTypes, argNames) = unzip args
            dupArgNames = dups argNames

        -- this check is performed later for class methods
        unless (null dupArgNames) $ Left $
            "In function " ++ showid f ++
            ", the following parameter names are used more than once: "
            ++ showListWith showid ", " dupArgNames

        argATypes <- forM argTypes $ \t -> do
            -- when (t == Null) $
            --     Left $ "Function " ++ showid f ++ " has an argument of type Null"
            case checkType absParams cParams cθ pars constraints insMap supMap [] t of
                Left err ->
                    Left $ "While checking the validity of argument types in function "
                        ++ showid f ++ ":\n" ++ err
                Right at -> return at

        retAType <- do
            case checkType absParams cParams cθ pars constraints insMap supMap [] ret of
                Left err ->
                    Left $ "While checking the return type of function "
                        ++ showid f ++ ":\n" ++ err
                Right rt -> return rt

        return (f, (pars, argATypes, retAType))

-- build insInfo by converting types from Type to A.Type
buildInsInfo :: Map AbsName [TypeVar]
             -> Map CName [TypeVar]
             -> Map CName (Map TypeVar [Type])
             -> Map CName (Map AbsName [Type])
             -> SupMap
             -> Either TypeError InsInfo
buildInsInfo absParams cParams cθ insMap supMap = do
    insInfo_ <- forM (Map.toList insMap) $ \(cname, absMap) -> do
        absMap' <- traverse
            (traverse
                (checkType absParams cParams cθ
                (fromJust' cname "cParams" (Map.lookup cname cParams))
                (fromJust' cname "cθ" (Map.lookup cname cθ)) insMap supMap []))
            absMap
        return (cname, absMap')

    let insInfo :: InsInfo
        insInfo = Map.fromList insInfo_
    
    return insInfo

-- build Θ contexts by converting types from Type to A.Type
convertΘs :: Map AbsName [TypeVar]
          -> Map CName [TypeVar]
          -> Map FName [TypeVar]
          -> Map CName (Map TypeVar [Type])
          -> Map FName (Map TypeVar [Type])
          -> Map CName (Map AbsName [Type])
          -> SupMap
          -> Either TypeError (Map CName Θ, Map FName Θ)
convertΘs absParams cParams fParams cθ fθ insMap supMap = do
    let go :: [TypeVar] -> Map TypeVar [Type] -> String -> Name -> Type
            -> Either TypeError A.Type
        go params θ def name t =
            case checkType absParams cParams cθ params θ insMap supMap [] t of
                Left err -> Left $
                    "While checking the validity of constraints in " ++
                    def ++ " " ++ showid name ++ ":\n" ++ err
                Right t_ -> Right t_

    -- build class' Θ by converting types from Type to A.Type
    cθ'_ <- forM (Map.toList cθ) $ \(cname, θ) -> do

        let params = fromJust' cname "cParams" $ Map.lookup cname cParams
        
        θ' <- traverse (traverse (go params θ "class" cname)) θ
        return (cname, θ')

    let cθ' :: Map CName Θ
        cθ' = Map.fromList cθ'_

    -- build functions' Θ by converting types from Type to A.Type
    fθ'_ <- forM (Map.toList fθ) $ \(fname, θ) -> do
        let params = fromJust' fname "fParams" $ Map.lookup fname fParams
        θ' <- traverse (traverse (go params θ "function" fname)) θ
        return (fname, θ')

    let fθ' :: Map FName Θ
        fθ' = Map.fromList fθ'_

    return (cθ',fθ')


buildClassInfo :: Map CName Θ
               -> [(CName, ([TypeVar], FieldMap, MethodMap))]
               -> [(CName, (AbsName, [A.Type], [Method], [A.MethodSig]))]
               -> ClassInfo
buildClassInfo cθ' classInfoChecked insChecked =
    let
        classInfo_ :: ClassInfo
        classInfo_ = Map.fromList
            [ (c, (pars, fromJust' c "cθ'" $ Map.lookup c cθ', fldmap, mmap))
            | (c, (pars, fldmap, mmap)) <- classInfoChecked]

        -- all instance method sigs for each class
        insMSigs :: Map CName [A.MethodSig]
        insMSigs = Map.fromListWith (++)
                    [ (cname, msigs)
                    | (cname, (_, _, _, msigs)) <- insChecked]

        -- add instance method sigs to class info
        addInsMethods :: CName -> ([TypeVar], Θ, FieldMap, MethodMap)
                                -> ([TypeVar], Θ, FieldMap, MethodMap)
        addInsMethods cname (pars, θ, flds, mthds) =
            case Map.lookup cname insMSigs of
                Nothing -> -- class implements no abstracts
                    (pars, θ, flds, mthds)
                Just msigs ->
                    let insMthds = Map.fromList
                            [ (mn, msig)
                            | msig@(A.MSig mn _ _) <- msigs]

                    in (pars, θ, flds, Map.union mthds insMthds)

        classInfo :: ClassInfo
        classInfo = Map.mapWithKey addInsMethods classInfo_

    in classInfo

-- for each class add its instance methods to its definition
addCDefs :: [Definition]
         -> [(CName, (AbsName, [A.Type], [Method], [A.MethodSig]))]
         -> [Definition]
addCDefs cDefs insChecked =
    let
        -- all instance method definitions for each class
        insMethods :: Map CName [Method]
        insMethods = Map.fromListWith (++)
                        [ (cname, mthds)
                        | (cname, (_, _, mthds, _)) <- insChecked]

        -- add instance method definitions to class definition
        addMethods :: Definition -> Definition
        addMethods (ClassDef cname tv cs mvdecls) =
            let newMethods = Map.findWithDefault [] cname insMethods
            in ClassDef cname tv cs (mvdecls ++ map MDecl newMethods)
        addMethods def = def

        cDefsComplete :: [Definition]
        cDefsComplete = map addMethods cDefs
    
    in cDefsComplete

-- build global context
buildΣ :: ([Definition],[Definition],[Definition],[Definition])
       -> Either TypeError (Σ, [Definition])
buildΣ (fDefs, cDefs, absDefs, insDefs) = do
    let
        fList   = map fromFunDef (fDefs ++ builtInFDefs)
        cList   = map fromCDef   cDefs
        absList = map fromAbsDef absDefs
        insTups = map fromInsDef insDefs
        (insList, insMthdList) = unzip insTups

        funcNames  = map fst fList
        classNames = map fst cList
        absNames = map fst absList -- built-in abstracts already in absDefs
        insPairs = map (second fst) insList

        -- detect duplicate definitions
        dupFunctions = dups funcNames
        dupFuncList = showListWith showid ", " dupFunctions
        dupClasses = dups classNames
        dupClassList = showListWith showid ", " dupClasses
        dupAbstracts = dups absNames
        dupAbsList = showListWith showid ", " dupAbstracts
        dupInsPairs = dups insPairs
        dupInsList =
            showListWith (\(c,a) -> "instance " ++ showid c ++ " of " ++ showid a)
                         "\n"
                         dupInsPairs

        -- detect use of names both as class and abstract
        dupCAs = dups $ classNames ++ absNames
        dupCAList = showListWith showid ", " dupCAs

        -- detect undefined types in instance declarations
        undefinedInsCs = rmDups (map fst insList) \\ classNames
        undefInsCList = showListWith showid ", " undefinedInsCs
        undefinedInsAs = rmDups (map (fst . snd) insList) \\ absNames
        undefInsAList = showListWith showid ", " undefinedInsAs

    -- report errors
    forM_ builtInFNames' $ \fn ->
        when (fn `elem` dupFunctions) $ Left $
            "Redefinition of built-in function " ++ showid fn
    forM_ builtInAbsNames $ \an ->
        when (an `elem` dupAbstracts) $ Left $
            "Redefinition of built-in abstract " ++ showid an
    unless (null dupFunctions) $ Left $
        "The following functions are defined more than once: " ++ dupFuncList
    unless (null dupClasses) $ Left $
        "The following classes are defined more than once: " ++ dupClassList
    unless (null dupAbstracts) $ Left $
        "The following abstracts are defined more than once: " ++ dupAbsList
    unless (null dupInsPairs) $ Left $
        "The following instances are defined more than once: " ++ dupInsList
    unless (null dupCAs) $ Left $
        "The following names are used both as class names and abstract names: "
            ++ dupCAList
    unless (null undefinedInsCs) $ Left $
        "The following classes are undefined, but are declared to instantiate an abstract: "
            ++ undefInsCList
    unless (null undefinedInsAs) $ Left $
        "The following abstracts are undefined, but are instantiated by classes: "
            ++ undefInsAList

    (absPairs, absOrdered) <- checkCyclicInheritance absDefs absNames

    checkDupFieldsMethods cList

    (absParams, cParams, fParams) <- checkTypeParams fList cList absList classNames absNames

    supMap <- checkExtensions absPairs absParams

    (cθ, fθ) <- buildΘs cList fList absParams

    let -- build map from classname to (map from absname to instance args)
        -- it is already checked that all (cname,absname) pairs
        -- are unique, therefore Map.union can be used
        insMap :: Map CName (Map AbsName [Type])
        insMap = Map.fromListWith Map.union
                    [ (c, Map.fromList [(absn, types)])
                    | (c, (absn, types)) <- insList]

    -- absInfoChecked :: [(AbsName, ([TypeVar], Map MethodName A.MethodSig))]
    absInfoChecked <- checkAbsInfo absList absParams cParams cθ insMap supMap

    -- absFullList :: [(AbsName, ([TypeVar], Map MethodName A.MethodSig))]
    absFullList <- addInheritedMethods absInfoChecked absOrdered supMap

    let absInfo :: AbsInfo
        absInfo = Map.fromList absFullList

    -- classInfoChecked :: [(CName, (Map FieldName A.Type, Map MethodName A.MethodSig))]
    classInfoChecked <- checkFieldsMSigs cList absParams cParams cθ insMap supMap

    -- insChecked :: [(CName, (AbsName, [A.Type], [Method], [A.MethodSig]))]
    insChecked <- checkInstanceDecls
        insMthdList classInfoChecked absParams cParams cθ insMap supMap absInfo

    -- fsigsChecked :: [(FName, ([A.Type], A.Type))]
    fsigsChecked <- checkFSigs fList fθ absParams cParams cθ insMap supMap

    -- insInfo :: InsInfo
    insInfo <- buildInsInfo absParams cParams cθ insMap supMap

    -- cθ',fθ' :: Map Name Θ
    (cθ',fθ') <- convertΘs absParams cParams fParams cθ fθ insMap supMap

    let

        classInfo :: ClassInfo
        classInfo = buildClassInfo cθ' classInfoChecked insChecked

        cDefsComplete :: [Definition]
        cDefsComplete = addCDefs cDefs insChecked

        -- build FSigs; argTypes and retType are already converted to A.Type
        fsigs_ :: FSigs
        fsigs_ = Map.fromList [ let θ = fromJust' f "fθ'" $ Map.lookup f fθ'
                                in (f, (pars, θ, argTypes, retType))
                              | (f, (pars, argTypes, retType)) <- fsigsChecked]
        
        -- add signatures of builtin functions
        fsigs :: FSigs
        fsigs = fsigs_ -- Map.union builtInFSigs fsigs_

    -- check validity of types in function and class method definitions
    -- e.g. in declarations 'Ty var;' check that Ty is a valid type
    checkTypesInMethods absParams cParams fParams cθ fθ insMap supMap cDefsComplete
    checkTypeInFunctions fθ absParams cParams fParams cθ insMap supMap fDefs

    return ((classInfo, absInfo, insInfo, supMap, fsigs), cDefsComplete)

-- for given class C, check validity of types appearing in its methods' bodies
-- with respect to C's type parameters and constraints
checkTypesInMethods :: Map AbsName [TypeVar]
                    -> Map CName [TypeVar]
                    -> Map FName [TypeVar]
                    -> Map CName (Map TypeVar [Type])
                    -> Map FName (Map TypeVar [Type])
                    -> Map CName (Map AbsName [Type])
                    -> SupMap
                    -> [Definition]
                    -> Either TypeError ()
checkTypesInMethods absParams cParams fParams cθ fθ insMap supMap defs = forM_ defs \def ->
    case def of
    (ClassDef cname _ _ mvdecls) -> do
        let mdecls = filter isMDecl mvdecls
            constraints = fromJust' cname "cθ" $ Map.lookup cname cθ
            params = fromJust' cname "cParams" $ Map.lookup cname cParams
        mapM_
            (checkTypesInMethod absParams cParams fParams cθ fθ params
                                constraints insMap supMap cname) mdecls
    _ -> error $ "checkTypesInMethods: " ++ show def


-- for each function f, check validity of types appearing in its body
-- with respect to f's type parameters and constraints
checkTypeInFunctions :: Map FName (Map AbsName [Type])
                     -> Map AbsName [TypeVar]
                     -> Map CName [TypeVar]
                     -> Map FName [TypeVar]
                     -> Map CName (Map TypeVar [Type])
                     -> Map CName (Map AbsName [Type])
                     -> SupMap
                     -> [Definition]
                     -> Either TypeError ()
checkTypeInFunctions fθ absParams cParams fParams cθ insMap supMap defs =
    forM_ defs \def ->
    case def of
    (FunDef f _ _ _ _ (Block stmts)) -> do
        -- the signature is already checked (as a top-level definition)
        let constraints = fromJust' f "fθ" $ Map.lookup f fθ
            params = fromJust' f "fParams" $ Map.lookup f fParams
        forM_ stmts $ \s ->
            case checkTypeInStmt absParams cParams fParams
                cθ fθ params constraints insMap supMap s of
                Left err -> Left $
                    "In (top-level) function " ++ showid f ++
                    ":\nIn statement '" ++ printTree s ++ "'\n" ++ err
                Right () -> return () 
    _ -> error $ "checkTypeInFunctions: " ++ show def

-- for each method m of class C, check validity of types appearing in its body
-- with respect to C's type parameters and constraints
checkTypesInMethod :: Map AbsName [TypeVar]
                    -> Map CName [TypeVar]
                    -> Map FName [TypeVar]
                    -> Map CName (Map TypeVar [Type])
                    -> Map FName (Map TypeVar [Type])
                    -> [TypeVar]
                    -> Map TypeVar [Type]
                    -> Map CName (Map AbsName [Type])
                    -> SupMap
                    -> CName
                    -> MVDecl
                    -> Either TypeError ()
checkTypesInMethod
    absParams cParams fParams cθ fθ params constraints insMap supMap cn mvdecl =

    let goType = checkType absParams cParams cθ params constraints insMap supMap []
    in case mvdecl of
    MDecl (Methd mn args_ ret (Block stmts)) -> do
        -- check signature (same way as in checkFSigs)
        let args = map (\(Argument t a) -> (a,t)) args_
            (argNames, argTypes) = unzip args
            dupArgNames = dups argNames
        
        unless (null dupArgNames) $ Left $
            "In method " ++ showid mn ++ " of class " ++ showid cn ++
            ", the following parameter names are used more than once: "
            ++ showListWith showid ", " dupArgNames

        forM_ argTypes $ \t -> do
            -- when (t == Null) $
            --     Left $ "Function " ++ showid mn ++ " has an argument of type Null"
            case goType t of
                Left err ->
                    Left $ "While checking the validity of argument types in method "
                        ++ showid mn ++ " of class " ++ showid cn ++ ":\n" ++ err
                Right _ -> return ()

        case goType ret of
            Left err ->
                Left $ "While checking the return type of method "
                    ++ showid mn ++ " of class " ++ showid cn ++ ":\n" ++ err
            Right _ -> return ()

        -- check that types in statements are valid
        forM_ stmts $ \s ->
            case checkTypeInStmt absParams cParams fParams
                cθ fθ params constraints insMap supMap s of
                Left err -> Left $
                    "In method " ++ showid mn ++ " of class " ++ showid cn ++
                    "\nIn statement '" ++ printTree s ++ "'\n" ++ err
                Right () -> return ()

    VDecl {} -> error $ "checkMDecl: " ++ show mvdecl

-- check validity of types appearing in the given statement, with respect to the type
-- parameters and constraints of the top-level definition in which this statement appears
checkTypeInStmt :: Map AbsName [TypeVar]
                -> Map CName [TypeVar]
                -> Map FName [TypeVar]
                -> Map CName (Map TypeVar [Type])
                -> Map FName (Map TypeVar [Type])
                -> [TypeVar]
                -> Map TypeVar [Type]
                -> Map CName (Map AbsName [Type])
                -> SupMap
                -> Stmt
                -> Either TypeError ()
checkTypeInStmt absParams cParams fParams cθ fθ params constraints insMap supMap stmt =
    let
    goExp =
        checkTypeInExp absParams cParams fParams cθ fθ params constraints insMap supMap
    goType =
        checkType absParams cParams cθ params constraints insMap supMap []
    goStmt =
        checkTypeInStmt absParams cParams fParams cθ fθ params constraints insMap supMap
    goStmts ss = forM_ ss $ \s ->
        case goStmt s of
            Left err -> Left $
                "In statement '" ++ printTree s ++ "'\n" ++ err
            Right () -> return ()
    in case stmt of
    (SBlock (Block ss)) ->
        goStmts ss

    (SDecl t _ maybeInit) -> do
        case goType t of
            Left err -> Left $
                "While checking validity of type " ++ showty t ++ ":\n" ++ err
            Right _ -> return ()
        case maybeInit of
            Init e -> goExp e
            NoInit -> return ()
    
    (SAssgn e1 e2) ->
        mapM_ goExp [e1,e2]
    
    (SReturn (IsExp e)) ->
        goExp e
    
    (SIf e (Block ss)) -> do
        goExp e
        goStmts ss

    (SIfElse e (Block ss1) (Block ss2)) -> do
        goExp e
        goStmts ss1
        goStmts ss2

    (SWhile e (Block ss)) -> do
        goExp e
        goStmts ss
    
    (SFor t _ e (Block ss)) -> do
        case goType t of
            Left err -> Left $
                "While checking validity of type " ++ showty t ++ ":\n" ++ err
            Right _ -> return ()
        goExp e
        goStmts ss
    
    (SExp e) ->
        goExp e
        
    _ -> return ()

-- check validity of types appearing in the given expression, with respect to the type
-- parameters and constraints of the top-level definition in which this expression appears
-- for function calls f<<ts>>(es), also check that f is defined and that f's constraints
-- are satisfied by instantiation f<<ts>>
checkTypeInExp :: Map AbsName [TypeVar]
               -> Map CName [TypeVar]
               -> Map FName [TypeVar]
               -> Map CName (Map TypeVar [Type])
               -> Map FName (Map TypeVar [Type])
               -> [TypeVar]
               -> Map TypeVar [Type]
               -> Map CName (Map AbsName [Type])
               -> SupMap
               -> Exp
               -> Either TypeError ()
checkTypeInExp absParams cParams fParams cθ fθ params constraints insMap supMap e =
    let
    goExp =
        checkTypeInExp absParams cParams fParams cθ fθ params constraints insMap supMap
    goType =
        checkType absParams cParams cθ params constraints insMap supMap []
    in case e of
    (EApp f ts_@(Types ts) es) -> do

        unless (Map.member f fθ) $ -- || f `elem` builtInFNames) $ -- or Map.member f fθ fParams
            Left $ "Call to unknown function " ++ showid f
        
        forM_ ts $ \t -> do
            case goType t of
                Left err -> Left $
                    "While checking validity of type arguments of function call "
                    ++ printTree e ++ "\nWhile checking the validity of type " ++ showty t 
                    ++ "\n" ++ err
                Right _ -> return ()
        
        -- similar to checkType's case for classes
        let fConstrs = fromJust' f "fθ" $ Map.lookup f fθ
            tvs   = fromJust' f "fParams" $ Map.lookup f fParams
            targs = ts
            larg  = length targs
            lpar  = length tvs

            substMap = Map.fromList $ zip tvs targs

            argConstraints :: [(Type, [Type])]
            argConstraints = [ let absList = fromJust' tv "fConstrs" $
                                           Map.lookup tv fConstrs
                                   constrs = map (substType substMap) absList
                               in (arg, constrs)
                             | (tv, arg) <- zip tvs targs ]

        if larg == lpar -- check arity
             -- check that type arguments satisfy f's constraints
            then case mapM_
                (checkTArg f absParams cParams cθ params constraints insMap supMap [])
                argConstraints of
                    Left err -> Left $
                        "While checking if the type arguments of function " ++ showid f
                        ++  showMaybeType ts_ ++ " satisfy " ++ showid f ++
                        "'s constraints:\n" ++ err
                    Right () -> return ()

            else Left $ "Wrong number of type arguments for function " ++
                        showid f ++ "\nExpected: " ++ show lpar ++
                        "\nGot:      " ++ show larg


        mapM_ goExp es
    
    (EApp f NoTypes es) -> do
        unless (Map.member f fθ) $ -- || f `elem` builtInFNames) $
            Left $ "Call to unknown function " ++ showid f
        
        -- f was called with no type arguments 
        -- check that it has no type parameters
        let tvs   = fromJust' f "fParams" $ Map.lookup f fParams
            lpar  = length tvs

        unless (lpar == 0) $
            Left $ "Wrong number of type arguments for function " ++
                showid f ++ "\nExpected: " ++ show lpar ++ "\nGot:      0"

        mapM_ goExp es

    (ENew t es) -> do
        case goType t of
            Left err -> Left $
                "While checking validity of type " ++ showty t ++
                " in allocation expression\n" ++ printTree e ++ "\n" ++ err
            Right _ -> return ()
        mapM_ goExp es

    (EIdx e1 e2)    -> mapM_ goExp [e1,e2]
    (EDotF e' _)    -> goExp e'
    (EDotM e' _ es) -> mapM_ goExp (e':es)
    (ENot e')       -> goExp e'
    (ENeg e')       -> goExp e'
    (EBWNot e')     -> goExp e'
    (EMul e1 _ e2)  -> mapM_ goExp [e1,e2]
    (EAdd e1 _ e2)  -> mapM_ goExp [e1,e2]
    (ERel e1 _ e2)  -> mapM_ goExp [e1,e2]
    (EBWAnd e1 e2)  -> mapM_ goExp [e1,e2]
    (EBWOr e1 e2)   -> mapM_ goExp [e1,e2]
    (EAnd e1 e2)    -> mapM_ goExp [e1,e2]
    (EOr e1 e2)     -> mapM_ goExp [e1,e2]

    _ -> return ()
