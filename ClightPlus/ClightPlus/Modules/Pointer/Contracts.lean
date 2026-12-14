module
public import ClightPlus.Modules.Pointer.Facts
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.Modules.Pointer
open CRIS Iris BI Iris.Std ModuleTemplate
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]
namespace Contracts
variable (env : Environment)
def pre (_args : Startup.arguments) (fn : ModuleTemplate.Function («Σ» := «Σ») AST.prog env) (marg arg : Any.t.{0}) : iProp «Σ» :=
  if fn.val = fname.funid "bump" then
    iprop(∃ (m : metadata) (b : block) (n : Int.int),
      ⌜marg = ((m, b, n)↑ : Any.t.{0}) ∧ arg = (([Vptr b Ptrofs.zero])↑ : Any.t.{0})⌝ ∗
      (live[m, Local, (1 : Iris.Std.Qp)] (Vptr b Ptrofs.zero)) ∗
      (Vptr b Ptrofs.zero ↦[m, (1 : Iris.Std.Qp)] encode_val Mint32 (Vint n)))
  else iprop(⌜arg = (([] : List val)↑ : Any.t.{0})⌝)

def post (_args : Startup.arguments) (fn : ModuleTemplate.Function («Σ» := «Σ») AST.prog env) (marg ret : Any.t.{0}) : iProp «Σ» :=
  if fn.val = fname.funid "bump" then
    iprop(∃ (m : metadata) (b : block) (n : Int.int),
      ⌜marg = ((m, b, n)↑ : Any.t.{0}) ∧ ret = (Vundef↑ : Any.t.{0})⌝ ∗
      (live[m, Local, (1 : Iris.Std.Qp)] (Vptr b Ptrofs.zero)) ∗
      (Vptr b Ptrofs.zero ↦[m, (1 : Iris.Std.Qp)] encode_val Mint32 (Vint (Int.add n Int.one))))
  else iprop(∃ n : Int.int, ⌜ret = ((Vint n)↑ : Any.t.{0})⌝)

def bump_pre (marg arg : Any.t.{0}) : iProp «Σ» :=
  iprop(∃ (m : metadata) (b : block) (n : Int.int),
    ⌜marg = ((m, b, n)↑ : Any.t.{0}) ∧ arg = (([Vptr b Ptrofs.zero])↑ : Any.t.{0})⌝ ∗
    (live[m, Local, (1 : Iris.Std.Qp)] (Vptr b Ptrofs.zero)) ∗
    (Vptr b Ptrofs.zero ↦[m, (1 : Iris.Std.Qp)] encode_val Mint32 (Vint n)))
def bump_post (marg ret : Any.t.{0}) : iProp «Σ» :=
  iprop(∃ (m : metadata) (b : block) (n : Int.int),
    ⌜marg = ((m, b, n)↑ : Any.t.{0}) ∧ ret = (Vundef↑ : Any.t.{0})⌝ ∗
    (live[m, Local, (1 : Iris.Std.Qp)] (Vptr b Ptrofs.zero)) ∗
    (Vptr b Ptrofs.zero ↦[m, (1 : Iris.Std.Qp)] encode_val Mint32 (Vint (Int.add n Int.one))))
def bump_spec : fspec.{0} «Σ» := fspec_simple (fun x => (bump_pre x, bump_post x))
def imports (_env : Environment) (_args : Startup.arguments) : specmap.{0} «Σ» :=
  (PartialMap.singleton (fname.funid "bump") (fspec_to_rel bump_spec), false)
def interface : Interface «Σ» where
  prog := AST.prog
  requirements := Facts.Requirements
  pre := pre
  post := post
  imports := imports
end Contracts
end
end ClightPlus.Modules.Pointer
