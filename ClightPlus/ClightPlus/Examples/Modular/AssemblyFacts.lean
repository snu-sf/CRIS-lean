module
public import ClightPlus.Examples.Modular.Callee
public import ClightPlus.Examples.Modular.Caller
public import ClightPlus.ProgramProof.ClightPlusModularCertification
import all Init.Data.String.Defs
@[expose] public section
namespace ClightPlus.ModularExample.Assembly
open CRIS Iris BI Iris.Std Iris.ProofMode ModuleTemplate ModularCertification AST Ctypes Clightdefs
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option smartUnfolding false
set_option allowUnsafeReducibility true in
attribute [local reducible]
  Ctypes.Linker_program Ctypes.Linker_fundef Ctypes.Linker_types
  Linker_prog Linker_def Linker_fundef Linker_vardef Linker_varinit
noncomputable section

def prog : Clight.program := Clightdefs.mkprogram []
  [(shared, Gvar v_shared), (main, Gfun (.Internal f_main)), (reader, Gfun (.Internal f_reader))]
  [shared, reader, main, shared, reader] main (by
    simp [wf_composites, build_composite_env, add_composite_definitions])
def sources : Coqlib.nlist Clight.program := .ncons caller (.nbase callee)
theorem linked : link_list sources = some prog := by with_unfolding_all rfl

theorem names : (get_genv prog).map Prod.fst = ["shared", "main", "read_shared"] := by
  simp [get_genv, prog, Clightdefs.mkprogram, shared, main, reader,
    Clightdefs.string_of_ident_of_string]
theorem wf : GEnv.wf (get_genv prog) := by
  unfold GEnv.wf
  rw [names]
  decide

theorem types : type_cond (get_genv prog) := by
  unfold type_cond get_genv
  rw [List.forall_iff_forall_mem]
  intro st IN
  obtain ⟨⟨id, gd⟩, _, rfl⟩ := List.mem_map.mp IN
  simp only [Any.upcast_downcast, ne_eq, Option.some_ne_none, not_false_eq_true]
theorem init : mem_init_cond (get_genv prog) (get_genv prog) := by
  refine ⟨types, ?_⟩
  intro name v IN
  unfold get_genv at IN
  obtain ⟨⟨id, gd⟩, IN, EQ⟩ := List.mem_map.mp IN
  have CAST := congrArg (fun x : String × Any.t.{0} =>
    Any.downcast (T := globdef Clight.fundef Ctypes.type) x.2) EQ
  simp only [Any.upcast_downcast, Option.some.injEq] at CAST
  subst gd
  simp only [prog, Clightdefs.mkprogram, List.mem_cons, List.not_mem_nil] at IN
  rcases IN with IN | IN | IN | IN
  · cases IN
    simp [v_shared, Genv.init_data_list_aligned, init_data_list_size,
      init_data_size, Ptrofs.max_unsigned, Ptrofs.wordsize, wordMaxUnsigned,
      wordModulus, Archi.ptr64]
    all_goals decide
  all_goals cases IN

theorem main_id : (CEnv.load_genvenv (get_genv prog)).id2blk "main" = some 1 := by
  simp [CEnv.load_genvenv, get_genv, prog, Clightdefs.mkprogram,
    shared, main, reader, Clightdefs.string_of_ident_of_string, find_idx_red]
theorem main_def : (get_genv prog)[1]? = some ("main",
    ((Gfun (.Internal f_main) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  simp [get_genv, prog, Clightdefs.mkprogram, main, Clightdefs.string_of_ident_of_string]
theorem reader_id : (CEnv.load_genvenv (get_genv prog)).id2blk "read_shared" = some 2 := by
  simp [CEnv.load_genvenv, get_genv, prog, Clightdefs.mkprogram,
    shared, main, reader, Clightdefs.string_of_ident_of_string, find_idx_red]
theorem reader_def : (get_genv prog)[2]? = some ("read_shared",
    ((Gfun (.Internal f_reader) : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  simp [get_genv, prog, Clightdefs.mkprogram, reader, Clightdefs.string_of_ident_of_string]
theorem shared_def : (get_genv prog)[0]? = some ("shared",
    ((Gvar v_shared : globdef Clight.fundef Ctypes.type)↑ : Any.t.{0})) := by
  simp [get_genv, prog, Clightdefs.mkprogram, shared, Clightdefs.string_of_ident_of_string]
theorem main_type : Clight.type_of_function f_main =
    Ctypes.Tfunction Ctypes.Tnil Ctypes.type_int32s cc_default := rfl

theorem input (args : Startup.arguments) :
    InitI.main_input prog args (get_genv prog) = some .Legacy := by
  apply InitI.main_input_legacy prog args (get_genv prog) 1 f_main
  · simpa [prog, Clightdefs.mkprogram, main, Clightdefs.string_of_ident_of_string] using main_id
  · simpa [prog, Clightdefs.mkprogram, main, Clightdefs.string_of_ident_of_string] using main_def
  · exact main_type
end
end ClightPlus.ModularExample.Assembly
