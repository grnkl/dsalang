-- Type-annotated syntax tree of DSALang

module Annotated where

import DSALang.Abs (Name(..), AddOp(..), MulOp(..), RelOp(..))

type Ident = Name

data Prog = Program [FunDef] [ClassDef] [AbsDef] [InsDef]

data FunDef = FunDef [Ident] Ident [(Ident,Type)] Type [TypeConstraint] Blk
data ClassDef = ClassDef Ident [Ident] [TypeConstraint] [(Ident,Type)] [Method] -- [MVDecl]
data AbsDef = AbsDef Ident [Ident] MaybeExtends [MethodSig]
data InsDef = InsDef Ident Ident [Type] -- instance Class of Abs<<Types>>

data TypeConstraint = TCon Ident [Type]

data Type
    = Int
    | Float
    | Bool
    | Char
    | Str
    | Null
    | Array Type
    | Class Ident [Type]
    | Abstract Ident [Type]
    | TypeVar Ident
    deriving (Eq, Show)

data Blk = Block [Stmt]

data Stmt
    = SBlock Blk
    | SDecl Type Ident [Exp] -- MaybeInit
    | SVarAssgn Exp Exp
    | SFldAssgn Exp Exp
    | SArrAssgn Exp Exp
    | SReturn [Exp] -- MaybeExp
    | SIf Exp Blk
    | SIfElse Exp Blk Blk
    | SWhile Exp Blk
    | SFor Type Ident Exp Blk
    | SExp Type Exp

data Exp
    = EVar Type Ident
    | ELitInt Integer
    | ELitFloat Double
    | ELitTrue
    | ELitFalse
    | EChar Char
    | EString String
    | ENull
    | ESelf Type
    | EApp Type Ident [Type] [Exp]
    | ENewObj Type [Exp]
    | ENewArr Type Exp -- array type, size exp
    | ENewStr Exp
    | EIdx Type Exp Exp
    | EArrLen Type Exp -- array type, array exp
    | EStrLen Exp
    | EFld Type Exp Ident
    | EMCall Type Type Exp Ident [Exp] -- retType objType obj mthdname args
    | ENeg Type Exp
    | ENot Exp
    | EBWNot Exp
    | EMul Type Exp MulOp Exp
    | EAdd Type Exp AddOp Exp
    | ERel Type Exp RelOp Exp
    | EBWAnd Exp Exp
    | EBWOr Exp Exp
    | EAnd Exp Exp
    | EOr Exp Exp

data Method = Methd Ident [(Ident,Type)] Type Blk

data MethodSig = MSig Ident [Type] Type
    deriving (Eq, Show)

data MaybeExtends = Extends Ident [Ident] | NoExt
