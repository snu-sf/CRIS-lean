/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.Imp
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # IMP notations and extraction example

Lean port of `sequential/imp_system/imp/ImpNotations.v`.
-/

namespace CRIS

noncomputable section

namespace ImpNotations

@[rocq_alias ImpNotations.Var_coerce]
def Var_coerce : String → expr := Var

@[rocq_alias ImpNotations.Lit_coerce]
def Lit_coerce : Int → expr := Lit

@[rocq_alias ImpNotations.Vint_coerce]
def Vint_coerce.{g} : Int → val.{g} := Vint

instance instCoeStringExpr : Coe String expr where
  coe := Var_coerce

instance instCoeIntExpr : Coe Int expr where
  coe := Lit_coerce

instance instCoeIntVal : Coe Int val.{g} where
  coe := Vint_coerce

scoped infix:50 " =? " => expr.Eq
scoped infix:50 " < " => expr.Lt
scoped infixl:65 " + " => expr.Plus
scoped infixl:65 " - " => expr.Minus
scoped infixl:70 " * " => expr.Mult
scoped infix:50 " <# " => expr.Lt
scoped infixl:65 " +# " => expr.Plus
scoped infixl:65 " -# " => expr.Minus
scoped infixl:70 " *# " => expr.Mult

scoped infix:60 " =# " => stmt.Assign
scoped infixr:55 " ;# " => stmt.Seq
scoped notation:60 "if# " i " then# " t " else# " e " fi#" => stmt.If i t e
scoped notation "skip#" => stmt.Skip
scoped notation:60 "return# " e => stmt.Assign "return" e
scoped macro:60 x:term " =@ " f:str "[" args:term,* "]" : term =>
  `(stmt.CallFun $x $f [$args,*])
scoped macro:60 x:term " =@ " f:ident "[" args:term,* "]" : term =>
  `(stmt.CallFun $x $f [$args,*])
scoped macro:60 x:term " =@ " "(" f:term ")" "[" args:term,* "]" : term =>
  `(stmt.CallFun $x $f [$args,*])
scoped macro:60 "@ " f:str "[" args:term,* "]" : term =>
  `(stmt.CallFun "_" $f [$args,*])
scoped macro:60 "@ " f:ident "[" args:term,* "]" : term =>
  `(stmt.CallFun "_" $f [$args,*])
scoped macro:60 "@ " "(" f:term ")" "[" args:term,* "]" : term =>
  `(stmt.CallFun "_" $f [$args,*])
scoped macro:60 x:term " =@* " fp:str "[" args:term,* "]" : term =>
  `(stmt.CallPtr $x (expr.Var $fp) [$args,*])
scoped macro:60 x:term " =@* " fp:ident "[" args:term,* "]" : term =>
  `(stmt.CallPtr $x $fp [$args,*])
scoped macro:60 x:term " =@* " "(" fp:term ")" "[" args:term,* "]" : term =>
  `(stmt.CallPtr $x $fp [$args,*])
scoped macro:60 "@* " fp:str "[" args:term,* "]" : term =>
  `(stmt.CallPtr "_" (expr.Var $fp) [$args,*])
scoped macro:60 "@* " fp:ident "[" args:term,* "]" : term =>
  `(stmt.CallPtr "_" $fp [$args,*])
scoped macro:60 "@* " "(" fp:term ")" "[" args:term,* "]" : term =>
  `(stmt.CallPtr "_" $fp [$args,*])
scoped macro:60 x:term " =@! " f:str "[" args:term,* "]" : term =>
  `(stmt.CallSys $x $f [$args,*])
scoped macro:60 x:term " =@! " f:ident "[" args:term,* "]" : term =>
  `(stmt.CallSys $x $f [$args,*])
scoped macro:60 x:term " =@! " "(" f:term ")" "[" args:term,* "]" : term =>
  `(stmt.CallSys $x $f [$args,*])
scoped macro:60 "@! " f:str "[" args:term,* "]" : term =>
  `(stmt.CallSys "_" $f [$args,*])
scoped macro:60 "@! " f:ident "[" args:term,* "]" : term =>
  `(stmt.CallSys "_" $f [$args,*])
scoped macro:60 "@! " "(" f:term ")" "[" args:term,* "]" : term =>
  `(stmt.CallSys "_" $f [$args,*])
scoped infix:60 " =#& " => stmt.AddrOf
scoped notation:60 x " =# " "malloc# " s => stmt.Malloc x s
scoped notation:60 "free# " p => stmt.Free p
scoped infix:60 " =#* " => stmt.Load
scoped infix:60 " *=# " => stmt.Store
scoped notation:60 x " =#( " a " == " b " )" => stmt.Cmp x a b

end ImpNotations

/-! ## Example -/

section Example_Extract

open ImpNotations
open scoped ImpNotations

@[rocq_alias factorial]
def factorial : stmt :=
  "fptr" =#& "factorial" ;#
  if# "input"
  then# "output" =@* "fptr" ["input" - (1 : Int)] ;#
        "output" =# "input" * "output"
  else# "output" =# (1 : Int)
  fi# ;#
  return# "output"

@[rocq_alias factorial_fundef]
def factorial_fundef : function :=
  { fn_params := ["input"]
    fn_vars := ["output", "fptr"]
    fn_body := factorial }

@[rocq_alias main]
def main : stmt :=
  "in" =@! "scanf" [] ;#
  "result" =@ "factorial" ["in"] ;#
  @! "printf" ["in"] ;#
  return# "result"

@[rocq_alias main_fundef]
def main_fundef : function :=
  { fn_params := []
    fn_vars := ["in", "result"]
    fn_body := main }

@[rocq_alias ex_extract]
def ex_extract.{g} : program.{g} :=
  { ext_vars := []
    ext_funs := []
    prog_vars := ([] : progVars.{g})
    prog_funs := [("factorial", factorial_fundef), ("main", main_fundef)] }

end Example_Extract

end

end CRIS
