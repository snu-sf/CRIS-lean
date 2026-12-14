module
public import ClightPlus.Examples.Pointer.PointerAll
public import ClightPlus.ProgramProof.ClightPlusArgsCertification
@[expose] public section
namespace ClightPlus.Pointer
open AST

theorem main_input_legacy (args : Startup.arguments) :
    InitI.main_input prog args (get_genv prog) = some .Legacy := by
  apply InitI.main_input_legacy prog args (get_genv prog) 57 f_main
  · simpa only [pointer_main, _main, Clightdefs.string_of_ident_of_string] using main_id
  · simpa only [pointer_main, _main, Clightdefs.string_of_ident_of_string] using main_def
  · simp [Clight.type_of_function, Ctypes.type_of_params, f_main, Clightdefs.tint, Ctypes.type_int32s]

theorem lmod_refinement_all_args : Certification.claim_all_args prog :=
  Certification.close_all_legacy prog main_input_legacy lmod_refinement
end ClightPlus.Pointer
