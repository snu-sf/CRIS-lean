module
public import ClightPlus.CompCert.Clightdefs
@[expose] public section
namespace ClightPlus.ModularExample.AST
open Ctypes Clight Clightdefs

def shared : ident := ident_of_string "shared"
def reader : ident := ident_of_string "read_shared"
def main : ident := ident_of_string "main"
def tmp : ident := ident_of_string "result"
def v_shared : globvar Ctypes.type :=
  ⟨tint, [Init_int32 (Int.repr 7)], false, false⟩
def f_reader : Clight.function :=
  ⟨tint, cc_default, [], [], [(tmp, tint)],
    .Ssequence (.Sset tmp (.Evar shared tint)) (.Sreturn (some (.Etempvar tmp tint)))⟩
def f_main : Clight.function :=
  ⟨tint, cc_default, [], [], [(tmp, tint)],
    .Ssequence (.Scall (some tmp) (.Evar reader (.Tfunction .Tnil tint cc_default)) [])
      (.Sreturn (some (.Etempvar tmp tint)))⟩
def callee : Clight.program := Clightdefs.mkprogram []
  [(shared, Gvar v_shared), (reader, Gfun (.Internal f_reader))] [shared, reader] main (by
    simp [wf_composites, build_composite_env, add_composite_definitions])
def caller : Clight.program := Clightdefs.mkprogram []
  [(shared, Gvar ⟨tint, [], false, false⟩),
    (reader, Gfun (.External (.EF_external "read_shared" (signature.mk [] (Tret ClightPlus.Tint) cc_default))
      .Tnil tint cc_default)), (main, Gfun (.Internal f_main))] [shared, reader, main] main (by
    simp [wf_composites, build_composite_env, add_composite_definitions])
end ClightPlus.ModularExample.AST
