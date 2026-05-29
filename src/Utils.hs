module Utils where

import qualified Annotated as A
-- import DSALang.Abs (Ident(..))
import DSALang.Abs (Name(..))
import qualified DSALang.Abs as Abs
import qualified Data.Map as Map
import qualified Data.Set as Set
import Data.Map (Map)
import Data.List (group, sort)
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Either (partitionEithers)
import Prelude hiding (abs)
import Print (showid, showListWith)

type Ident = Name

{-

Γ : Map Var Type

Σ : (classinfo, abstractinfo, instanceinfo, supermap, fsigs)

classinfo: map classname to tvars contraints (Map field type) (Map mthd msig) +methods from instances

abstractinfo: map absname to tvars maybeextends(?) (Map mthd msig) +msigs from supertype

instanceinfo: map cname (absname types)

supermap: map absname absname

fsigs: map fname to tvars argtypes retType

constraints : map typevar abstracts

Θ : Map TyVar [Abstract]
-}

type Δ = Map Ident A.Type

type Γ = [Δ]

type Σ = (ClassInfo, AbsInfo, InsInfo, SupMap, FSigs)

type CName = Ident
type AbsName = Ident
type FName = Ident
type FieldName = Ident
type MethodName = Ident
type TypeVar = Ident
type VarName = Ident

type ClassInfo = Map CName ([TypeVar], Θ, FieldMap, MethodMap)

type FieldMap = Map FieldName A.Type
type MethodMap = Map MethodName A.MethodSig

type AbsInfo = Map AbsName ([TypeVar], MethodMap)

type InsInfo = Map CName (Map AbsName [A.Type])

type SupMap = Map AbsName (AbsName, [TypeVar]) -- map abstract to its supertype

type FSigs = Map FName ([TypeVar], Θ, [A.Type], A.Type)

type Θ = Map TypeVar [A.Type]

type TypeError = String

-- string representation of types
showaty :: A.Type -> String
showaty A.Int = "Int"
showaty A.Float = "Float"
showaty A.Bool = "Bool"
showaty A.Null = "Null"
showaty A.Char = "Char"
showaty A.Str = "String"
showaty (A.Class c ts) = showid c ++ 
    if null ts then ""
    else "<<" ++ showListWith showaty ", " ts ++ ">>"
showaty (A.Abstract a ts) = showid a ++
    if null ts then ""
    else "<<" ++ showListWith showaty ", " ts ++ ">>"
showaty (A.TypeVar tv) = showid tv
showaty (A.Array t) = "Array[" ++ showaty t ++ "]"

showMSig :: A.MethodSig -> String
showMSig (A.MSig m args ret) =
    "function " ++ showid m ++ "(" ++
    showListWith showaty ", " args ++
    ") -> " ++ showaty ret

-- convert list of types to MaybeTypes
toMaybeType :: [Abs.Type] -> Abs.MaybeTypes
toMaybeType [] = Abs.NoTypes
toMaybeType ts = Abs.Types ts

-- convert MaybeAs [a] to [a]
maybeTypesToList :: Abs.MaybeTypes -> [Abs.Type]
maybeTypesToList (Abs.Types ts) = ts
maybeTypesToList  Abs.NoTypes   = []

maybeTVsToList :: Abs.MaybeTypeVars -> [TypeVar]
maybeTVsToList (Abs.TypeVars tvs) = tvs
maybeTVsToList  Abs.NoTypeVs      = []

maybeTypeConstraintsToList :: Abs.MaybeTypeConstraints -> [Abs.TypeConstraint]
maybeTypeConstraintsToList (Abs.TypeConstraints cs) = cs
maybeTypeConstraintsToList  Abs.NoTypeConstr        = []

-- use this only when successful map lookup is guaranteed
-- if lookup fails, there's a bug
fromJust' :: (Show b) => b -> String -> Maybe a -> a
fromJust' _ _ (Just a) = a
fromJust' b s Nothing = error $ "fromJust: lookup " ++ show b ++ " in map " ++ s

-- split list of definitions to function, class, abstract and instance defs
partitionDefs :: [Abs.Definition] -> ([Abs.Definition], -- function defs
                                      [Abs.Definition], -- class    defs
                                      [Abs.Definition], -- abstract defs
                                      [Abs.Definition]) -- instance defs
partitionDefs = foldr go ([],[],[],[])
    where
        go def (fs, cs, as, is) =
            case def of
                Abs.FunDef      {} -> (def:fs, cs    , as    ,     is)
                Abs.ClassDef    {} -> (fs    , def:cs, as    ,     is)
                Abs.AbsDef      {} -> (fs    , cs    , def:as,     is)
                Abs.InstanceDef {} -> (fs    , cs    , as    , def:is)

-- extract class info from class definition to facilitate checks
-- and the creation of the ClassInfo context
fromCDef :: Abs.Definition -> (CName,                                  -- class names
                                ([TypeVar],                            -- type variables
                                 [(TypeVar, [(AbsName, [Abs.Type])])], -- constraints
                                 [(FieldName, Abs.Type)],              -- class fields
                                 [(MethodName, Abs.MethodSig)]         -- class methods
                                )
                              )
fromCDef (Abs.ClassDef cname tvars constraints mvdecls) =
    let
        constraints' = map fromTypeConstraint $
                        maybeTypeConstraintsToList constraints
        tvars' = maybeTVsToList tvars
        mname (Abs.Methd name _ _ _) = name
        split (Abs.VDecl t f) = Left (f,t)
        split (Abs.MDecl m)   = Right (mname m, getMSig m)
        (fields, mthds) = partitionEithers $ map split mvdecls
    in (cname, (tvars', constraints', fields, mthds))
fromCDef _ = error "fromCDef error: not a class definition"

isMDecl :: Abs.MVDecl -> Bool
isMDecl (Abs.MDecl _) = True
isMDecl _             = False

-- return signature of given method
getMSig :: Abs.Method -> Abs.MethodSig
getMSig (Abs.Methd mn args ret _) =
    Abs.MSig mn (map (\(Abs.Argument t _) -> Abs.SigArg t) args) ret

-- convert type constraint to a mapping from typevar to the list of abstracts
fromTypeConstraint :: Abs.TypeConstraint -> (TypeVar, [(AbsName, [Abs.Type])])
fromTypeConstraint (Abs.TypeConstr tvar absList) = (tvar, map fromAbstract absList)

fromAbstract :: Abs.Abstract -> (AbsName, [Abs.Type])
fromAbstract (Abs.Abstract absName maybeTypes) = 
    let
        types = maybeTypesToList maybeTypes
    in (absName, types)

-- extract abstract info from definition to facilitate checks
-- and the creation of the AbsInfo context
fromAbsDef :: Abs.Definition -> (AbsName, ([TypeVar], [(MethodName, Abs.MethodSig)]))
fromAbsDef (Abs.AbsDef absname tvars _ msigs) =
    let
        tvars' = maybeTVsToList tvars

        go :: Abs.MethodSig -> (MethodName, Abs.MethodSig)
        go sig@(Abs.MSig name _ _) = (name, sig)

    in (absname, (tvars', map go msigs))
fromAbsDef _ = error "fromAbsDef error: not an abstract definition"

-- extract instance info from instance declarations to facilitate checks,
-- the creation of the InsInfo context and the collection of all class methods
fromInsDef :: Abs.Definition -> ((CName, (AbsName, [Abs.Type])),
                                 (CName, (AbsName, [Abs.Type], [Abs.Method], [Abs.MethodSig])))
fromInsDef (Abs.InstanceDef cname (Abs.Abstract absname types) methods) =
    let
        types' = maybeTypesToList types
        methodsigs = map getMSig methods
    in ((cname, (absname, types')),(cname, (absname, types', methods, methodsigs)))
fromInsDef _ = error "fromInsDef error: not an instance declaration"

-- extract function signature and argument name to facilitate checks
-- and the creation of the FSigs context
fromFunDef :: Abs.Definition -> (FName,
                                 ([TypeVar],
                                  [(TypeVar, [(AbsName,[Abs.Type])])],
                                  [(Abs.Type, Ident)], Abs.Type)
                                )
fromFunDef (Abs.FunDef fname tvars args retType constraints _) =
    let
        constraints' = map fromTypeConstraint $
                        maybeTypeConstraintsToList constraints
        tvars' = maybeTVsToList tvars
        args'  = map (\(Abs.Argument t n) -> (t,n)) args
    in (fname, (tvars', constraints', args', retType))
fromFunDef _ = error "fromFunDef error: not a function definition"


-- remove duplicates from given list (does not preserve order)
rmDups :: (Ord a) => [a] -> [a]
rmDups = Set.toList . Set.fromList

-- find duplicate elements in given list
dups :: Ord a => [a] -> [a]
dups = map head . filter ((>1) . length) . group . sort

-- extract abstract names and subtype relations from definitions
-- to check for cyclic inheritance and find topological ordering of abstracts
toPair :: Abs.Definition -> Either (AbsName, (AbsName, [TypeVar])) AbsName
toPair (Abs.AbsDef sub _ (Abs.Extends sup tvs) _) = Left (sub, (sup, maybeTVsToList tvs))
toPair (Abs.AbsDef abs _ Abs.NoExt _) = Right abs
toPair _ = error "toPair: not an abstract definition"

-- tuple accessors
fst3 :: (a,b,c) -> a
fst3 (a,_,_) = a
fst4 :: (a,b,c,d) -> a
fst4 (a,_,_,_) = a
fst5 :: (a,b,c,d,e) -> a
fst5 (a,_,_,_,_) = a

snd3 :: (a,b,c) -> b
snd3 (_,b,_) = b
snd4 :: (a,b,c,d) -> b
snd4 (_,b,_,_) = b
snd5 :: (a,b,c,d,e) -> b
snd5 (_,b,_,_,_) = b

thd3 :: (a,b,c) -> c
thd3 (_,_,c) = c
thd4 :: (a,b,c,d) -> c
thd4 (_,_,c,_) = c

frth4 :: (a,b,c,d) -> d
frth4 (_,_,_,d) = d

fth5 :: (a,b,c,d,e) -> e
fth5 (_,_,_,_,e) = e

-- return abstracts in topological order (abstracts that don't extend others go first)
topSort :: Map AbsName AbsName -> [Ident]
topSort supermap = reverse $ go (Map.keys supermap) [] []
  where
    go [] _ sorted = sorted
    go (cls:rest) visited sorted
      | cls `elem` visited = go rest visited sorted
      | otherwise          = let (vst, srt) = dfs visited cls []
                             in  go rest vst (srt ++ sorted)

    dfs :: [Ident] -> Ident -> [Ident] -> ([Ident], [Ident])
    dfs visited cls sorted
      | cls `elem` visited = (visited, sorted)
      | otherwise          = case Map.lookup cls supermap of
          Nothing     -> (cls:visited, cls:sorted)
          Just parent -> let (vst, srt) = dfs (cls:visited) parent sorted
                         in  (vst, cls:srt)

-- check for cyclical inheritance
cycleCheck :: Map AbsName AbsName -> Maybe Ident
cycleCheck supermap = listToMaybe $ mapMaybe (dfs []) (Map.keys supermap)
  where
    dfs :: [Ident] -> Ident -> Maybe Ident
    dfs visited cls
      | cls `elem` visited = Just cls
      | otherwise = case Map.lookup cls supermap of
          Nothing -> Nothing
          Just parent -> dfs (cls:visited) parent

-- each class' fieldmap serves as the outermost local variable context block
getFieldMap :: CName -> ClassInfo -> FieldMap
getFieldMap cn ci = thd4 $ fromJust' cn "ci" $ Map.lookup cn ci

-- substitute type variables in given type based on given mapping
substType :: Map TypeVar Abs.Type -> Abs.Type -> Abs.Type
substType σ t = case t of
    Abs.TName n ts -> case Map.lookup n σ of
        Just sub -> sub
        Nothing  -> Abs.TName n (toMaybeType $ map (substType σ) (maybeTypesToList ts))
    Abs.Array base -> Abs.Array (substType σ base)
    prm -> prm

-- substitute type variables in given type based on given mapping
substAType :: Map TypeVar A.Type -> A.Type -> A.Type
substAType σ t = case t of
    A.TypeVar tv -> Map.findWithDefault t tv σ
    A.Array base -> A.Array (substAType σ base)
    A.Abstract name ts -> A.Abstract name (map (substAType σ) ts)
    A.Class name ts -> A.Class name (map (substAType σ) ts)
    prm -> prm

-- substitute type variables in given signature based on given mapping
substMSig :: Map TypeVar A.Type -> A.MethodSig -> A.MethodSig
substMSig σ (A.MSig name args ret) =
    A.MSig name (map (substAType σ) args) (substAType σ ret)

-- use contexts to build definitions for the type-annotated AST
toAbsDefs :: AbsInfo -> SupMap -> [A.AbsDef]
toAbsDefs absInfo supMap =
    let
        getExt :: AbsName -> A.MaybeExtends
        getExt aname = case Map.lookup aname supMap of
            Just (sup, targs) -> A.Extends sup targs
            Nothing -> A.NoExt
    in
        [ A.AbsDef aname tpars (getExt aname) (Map.elems methodMap)
        | (aname, (tpars, methodMap)) <- Map.toList absInfo]

-- use InsInfo context to build definitions for the type-annotated AST
toInsDefs :: InsInfo -> [A.InsDef]
toInsDefs insInfo =
    [ A.InsDef cname aname targs
    | (cname, absMap) <- Map.toList insInfo
    , (aname, targs)  <- Map.toList absMap]

-- convert Abs.Type to A.Type, assuming that all types have already been validated
fromType :: Σ -> Abs.Type -> A.Type
fromType σ@(classInfo, absInfo, _, _, _) t =
    let fromTypes ts = map (fromType σ) (maybeTypesToList ts)
    in case t of
    Abs.Int -> A.Int
    Abs.Float -> A.Float
    Abs.Bool -> A.Bool
    Abs.Chr -> A.Char
    Abs.Str -> A.Str
    Abs.Null -> A.Null
    Abs.Array base -> A.Array $ fromType σ base
    Abs.TName n ts
        | Map.member n classInfo -> A.Class n $ fromTypes ts -- class
        | Map.member n absInfo -> A.Abstract n $ fromTypes ts -- abstract
        | ts == Abs.NoTypes -> A.TypeVar n            -- must be a typevar
        | otherwise -> error $ "fromType: " ++ show t -- unknown type (unexpected)


isClass :: A.Type -> Bool
isClass A.Class {} = True
isClass _ = False

fromClass :: A.Type -> CName
fromClass (A.Class cn _) = cn
fromClass t = error $ "fromClass: " ++ showaty t

-- true iff given type is a class, an abstract, or a type variable
isTName :: A.Type -> Bool
isTName t = case t of
    A.Abstract {} -> True
    A.Class    {} -> True
    A.TypeVar  {} -> True
    _             -> False

-- true iff given type is a class or an abstract
isCA :: A.Type -> Bool
isCA t = case t of
    A.Abstract {} -> True
    A.Class    {} -> True
    _             -> False

-- true iff given type is a type variable
isTV :: A.Type -> Bool
isTV (A.TypeVar _) = True
isTV _ = False
