/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.IntPtrRel
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Known CompCert builtin functions

This is the computational slice of `Builtins0.v`, the x86 `Builtins1.v`, and
`Builtins.v` used by `ClightPlusFungen.v`.  The executable projection of Coq's
`builtin_sem` is represented directly; its semantic properties are ported
separately below as this dependency slice needs them.
-/

namespace ClightPlus

@[rocq_alias builtin_sem]
abbrev builtin_sem (_tret : rettype) := List val → Option val

@[rocq_alias val_opt_has_rettype]
def val_opt_has_rettype (ov : Option val) (t : rettype) : Prop :=
  match ov with
  | some v => Val.has_rettype v t
  | none => True

@[rocq_alias val_opt_inject]
def val_opt_inject (j : meminj) (ov ov' : Option val) : Prop :=
  match ov, ov' with
  | none, _ => True
  | some v, some v' => Val.inject j v v'
  | _, none => False

@[rocq_alias val_opt_binded]
def val_opt_binded (m : Mem.mem) (ov ov' : Option val) : Prop :=
  match ov, ov' with
  | none, _ => True
  | some v, some v' => val_intptr m v v'
  | _, none => False

def mkSignature (args : List typ) (res : rettype) : signature where
  sig_args := args
  sig_res := res
  sig_cc := cc_default

def reverseBytesAux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, z => (z % 256) * 256 ^ n + reverseBytesAux n (z / 256)

def reverseBytes (n : Nat) (z : _root_.Int) : _root_.Int :=
  reverseBytesAux n z.toNat

def valNegr : val → val
  | Vlong n => Vlong (Int64.neg n)
  | _ => Vundef

def valMull : val → val → val
  | Vint n1, Vint n2 => Vlong (Int64.mul' n1 n2)
  | _, _ => Vundef

def valDivls : val → val → Option val
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero ||
          (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone) then none
      else some (Vlong (Int64.divs n1 n2))
  | _, _ => none

def valModls : val → val → Option val
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero ||
          (Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone) then none
      else some (Vlong (Int64.mods n1 n2))
  | _, _ => none

def valDivlu : val → val → Option val
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.divu n1 n2))
  | _, _ => none

def valModlu : val → val → Option val
  | Vlong n1, Vlong n2 =>
      if Int64.eq n2 Int64.zero then none else some (Vlong (Int64.modu n1 n2))
  | _, _ => none

def valShll : val → val → val
  | Vlong n1, Vint n2 =>
      if Int.ltu n2 Int64.iwordsize' then Vlong (Int64.shl' n1 n2) else Vundef
  | _, _ => Vundef

def valShrl : val → val → val
  | Vlong n1, Vint n2 =>
      if Int.ltu n2 Int64.iwordsize' then Vlong (Int64.shr' n1 n2) else Vundef
  | _, _ => Vundef

def valShrlu : val → val → val
  | Vlong n1, Vint n2 =>
      if Int.ltu n2 Int64.iwordsize' then Vlong (Int64.shru' n1 n2) else Vundef
  | _, _ => Vundef

@[rocq_alias standard_builtin]
inductive standard_builtin : Type where
  | BI_select (t : typ)
  | BI_fabs
  | BI_fabsf
  | BI_fsqrt
  | BI_negl
  | BI_addl
  | BI_subl
  | BI_mull
  | BI_i16_bswap
  | BI_i32_bswap
  | BI_i64_bswap
  | BI_unreachable
  | BI_i64_umulh
  | BI_i64_smulh
  | BI_i64_sdiv
  | BI_i64_udiv
  | BI_i64_smod
  | BI_i64_umod
  | BI_i64_shl
  | BI_i64_shr
  | BI_i64_sar
  | BI_i64_dtos
  | BI_i64_dtou
  | BI_i64_stod
  | BI_i64_utod
  | BI_i64_stof
  | BI_i64_utof
  deriving DecidableEq

export standard_builtin
  (BI_select BI_fabs BI_fabsf BI_fsqrt BI_negl BI_addl BI_subl BI_mull BI_i16_bswap
    BI_i32_bswap BI_i64_bswap BI_unreachable BI_i64_umulh BI_i64_smulh BI_i64_sdiv
    BI_i64_udiv BI_i64_smod BI_i64_umod BI_i64_shl BI_i64_shr BI_i64_sar BI_i64_dtos
    BI_i64_dtou BI_i64_stod BI_i64_utod BI_i64_stof BI_i64_utof)

@[rocq_alias standard_builtin_table]
def standard_builtin_table : List (String × standard_builtin) :=
  [("__builtin_sel", BI_select Tint),
   ("__builtin_sel", BI_select Tlong),
   ("__builtin_sel", BI_select Tfloat),
   ("__builtin_sel", BI_select Tsingle),
   ("__builtin_fabs", BI_fabs),
   ("__builtin_fabsf", BI_fabsf),
   ("__builtin_fsqrt", BI_fsqrt),
   ("__builtin_sqrt", BI_fsqrt),
   ("__builtin_negl", BI_negl),
   ("__builtin_addl", BI_addl),
   ("__builtin_subl", BI_subl),
   ("__builtin_mull", BI_mull),
   ("__builtin_bswap16", BI_i16_bswap),
   ("__builtin_bswap", BI_i32_bswap),
   ("__builtin_bswap32", BI_i32_bswap),
   ("__builtin_bswap64", BI_i64_bswap),
   ("__builtin_unreachable", BI_unreachable),
   ("__compcert_i64_umulh", BI_i64_umulh),
   ("__compcert_i64_smulh", BI_i64_smulh),
   ("__compcert_i64_sdiv", BI_i64_sdiv),
   ("__compcert_i64_udiv", BI_i64_udiv),
   ("__compcert_i64_smod", BI_i64_smod),
   ("__compcert_i64_umod", BI_i64_umod),
   ("__compcert_i64_shl", BI_i64_shl),
   ("__compcert_i64_shr", BI_i64_shr),
   ("__compcert_i64_sar", BI_i64_sar),
   ("__compcert_i64_dtos", BI_i64_dtos),
   ("__compcert_i64_dtou", BI_i64_dtou),
   ("__compcert_i64_stod", BI_i64_stod),
   ("__compcert_i64_utod", BI_i64_utod),
   ("__compcert_i64_stof", BI_i64_stof),
   ("__compcert_i64_utof", BI_i64_utof)]

@[rocq_alias standard_builtin_sig]
def standard_builtin_sig : standard_builtin → signature
  | BI_select t => mkSignature [Tint, t, t] (rettype.Tret t)
  | BI_fabs | BI_fsqrt => mkSignature [Tfloat] (rettype.Tret Tfloat)
  | BI_fabsf => mkSignature [Tsingle] (rettype.Tret Tsingle)
  | BI_negl => mkSignature [Tlong] (rettype.Tret Tlong)
  | BI_addl | BI_subl | BI_i64_umulh | BI_i64_smulh | BI_i64_sdiv | BI_i64_udiv
  | BI_i64_smod | BI_i64_umod => mkSignature [Tlong, Tlong] (rettype.Tret Tlong)
  | BI_mull => mkSignature [Tint, Tint] (rettype.Tret Tlong)
  | BI_i32_bswap | BI_i16_bswap => mkSignature [Tint] (rettype.Tret Tint)
  | BI_i64_bswap => mkSignature [Tlong] (rettype.Tret Tlong)
  | BI_unreachable => mkSignature [] rettype.Tvoid
  | BI_i64_shl | BI_i64_shr | BI_i64_sar =>
      mkSignature [Tlong, Tint] (rettype.Tret Tlong)
  | BI_i64_dtos | BI_i64_dtou => mkSignature [Tfloat] (rettype.Tret Tlong)
  | BI_i64_stod | BI_i64_utod => mkSignature [Tlong] (rettype.Tret Tfloat)
  | BI_i64_stof | BI_i64_utof => mkSignature [Tlong] (rettype.Tret Tsingle)

@[rocq_alias standard_builtin_sem]
def standard_builtin_sem (b : standard_builtin) :
    builtin_sem (standard_builtin_sig b).sig_res :=
  match b with
  | BI_select t => fun vargs =>
      match vargs with
      | [Vint n, v1, v2] => some (Val.normalize (if Int.eq n Int.zero then v2 else v1) t)
      | _ => none
  | BI_fabs => fun vargs =>
      match vargs with
      | [v] => some (match v with | Vfloat f => Vfloat (Float.abs f) | _ => Vundef)
      | _ => none
  | BI_fabsf => fun vargs =>
      match vargs with
      | [v] => some (match v with | Vsingle f => Vsingle (Float32.abs f) | _ => Vundef)
      | _ => none
  | BI_fsqrt => fun vargs =>
      match vargs with
      | [v] => some (match v with | Vfloat f => Vfloat (Float.sqrt f) | _ => Vundef)
      | _ => none
  | BI_negl => fun vargs => match vargs with | [v] => some (valNegr v) | _ => none
  | BI_addl => fun vargs => match vargs with | [v1, v2] => some (Val.addl v1 v2) | _ => none
  | BI_subl => fun vargs => match vargs with | [v1, v2] => some (Val.subl v1 v2) | _ => none
  | BI_mull => fun vargs => match vargs with | [v1, v2] => some (valMull v1 v2) | _ => none
  | BI_i16_bswap => fun vargs =>
      match vargs with
      | [v] => some (match v with
          | Vint n => Vint (Int.repr (reverseBytes 2 (Int.unsigned n)))
          | _ => Vundef)
      | _ => none
  | BI_i32_bswap => fun vargs =>
      match vargs with
      | [v] => some (match v with
          | Vint n => Vint (Int.repr (reverseBytes 4 (Int.unsigned n)))
          | _ => Vundef)
      | _ => none
  | BI_i64_bswap => fun vargs =>
      match vargs with
      | [v] => some (match v with
          | Vlong n => Vlong (Int64.repr (reverseBytes 8 (Int64.unsigned n)))
          | _ => Vundef)
      | _ => none
  | BI_unreachable => fun _ => none
  | BI_i64_umulh => fun vargs =>
      match vargs with
      | [v1, v2] => some (match v1, v2 with
          | Vlong n1, Vlong n2 => Vlong (Int64.mulhu n1 n2)
          | _, _ => Vundef)
      | _ => none
  | BI_i64_smulh => fun vargs =>
      match vargs with
      | [v1, v2] => some (match v1, v2 with
          | Vlong n1, Vlong n2 => Vlong (Int64.mulhs n1 n2)
          | _, _ => Vundef)
      | _ => none
  | BI_i64_sdiv => fun vargs => match vargs with | [v1, v2] => valDivls v1 v2 | _ => none
  | BI_i64_udiv => fun vargs => match vargs with | [v1, v2] => valDivlu v1 v2 | _ => none
  | BI_i64_smod => fun vargs => match vargs with | [v1, v2] => valModls v1 v2 | _ => none
  | BI_i64_umod => fun vargs => match vargs with | [v1, v2] => valModlu v1 v2 | _ => none
  | BI_i64_shl => fun vargs => match vargs with | [v1, v2] => some (valShll v1 v2) | _ => none
  | BI_i64_shr => fun vargs => match vargs with | [v1, v2] => some (valShrlu v1 v2) | _ => none
  | BI_i64_sar => fun vargs => match vargs with | [v1, v2] => some (valShrl v1 v2) | _ => none
  | BI_i64_dtos => fun vargs =>
      match vargs with
      | [v] => match v with | Vfloat f => (Float.to_long f).map Vlong | _ => none
      | _ => none
  | BI_i64_dtou => fun vargs =>
      match vargs with
      | [v] => match v with | Vfloat f => (Float.to_longu f).map Vlong | _ => none
      | _ => none
  | BI_i64_stod => fun vargs =>
      match vargs with
      | [v] => some (match v with | Vlong n => Vfloat (Float.of_long n) | _ => Vundef)
      | _ => none
  | BI_i64_utod => fun vargs =>
      match vargs with
      | [v] => some (match v with | Vlong n => Vfloat (Float.of_longu n) | _ => Vundef)
      | _ => none
  | BI_i64_stof => fun vargs =>
      match vargs with
      | [v] => some (match v with | Vlong n => Vsingle (Float32.of_long n) | _ => Vundef)
      | _ => none
  | BI_i64_utof => fun vargs =>
      match vargs with
      | [v] => some (match v with | Vlong n => Vsingle (Float32.of_longu n) | _ => Vundef)
      | _ => none

@[rocq_alias platform_builtin]
inductive platform_builtin : Type where
  | BI_fmin
  | BI_fmax
  deriving DecidableEq

export platform_builtin (BI_fmin BI_fmax)

@[rocq_alias platform_builtin_table]
def platform_builtin_table : List (String × platform_builtin) :=
  [("__builtin_fmin", BI_fmin), ("__builtin_fmax", BI_fmax)]

@[rocq_alias platform_builtin_sig]
def platform_builtin_sig (_b : platform_builtin) : signature :=
  mkSignature [Tfloat, Tfloat] (rettype.Tret Tfloat)

@[rocq_alias platform_builtin_sem]
def platform_builtin_sem (b : platform_builtin) :
    builtin_sem (platform_builtin_sig b).sig_res := fun vargs =>
  match vargs with
  | [v1, v2] => some <| match v1, v2 with
      | Vfloat f1, Vfloat f2 =>
          match b, Float.compare f1 f2 with
          | BI_fmin, some .eq | BI_fmin, some .lt => Vfloat f1
          | BI_fmin, some .gt | BI_fmin, none => Vfloat f2
          | BI_fmax, some .eq | BI_fmax, some .gt => Vfloat f1
          | BI_fmax, some .lt | BI_fmax, none => Vfloat f2
      | _, _ => Vundef
  | _ => none

@[rocq_alias lookup_builtin]
def lookup_builtin {A : Type} (sig_of : A → signature) (name : String)
    (sg : signature) : List (String × A) → Option A
  | [] => none
  | (n, b) :: l =>
      if name = n && sg = sig_of b then some b else lookup_builtin sig_of name sg l

@[rocq_alias builtin_function]
inductive builtin_function : Type where
  | BI_standard (b : standard_builtin)
  | BI_platform (b : platform_builtin)
  deriving DecidableEq

export builtin_function (BI_standard BI_platform)

@[rocq_alias builtin_function_sig]
def builtin_function_sig : builtin_function → signature
  | BI_standard b => standard_builtin_sig b
  | BI_platform b => platform_builtin_sig b

@[rocq_alias builtin_function_sem]
def builtin_function_sem (b : builtin_function) :
    builtin_sem (builtin_function_sig b).sig_res :=
  match b with
  | BI_standard b => standard_builtin_sem b
  | BI_platform b => platform_builtin_sem b

private theorem normalize_well_typed (v : val) (t : typ) :
    Val.has_type (Val.normalize v t) t := by
  cases v <;> cases t <;>
    simp only [Val.normalize, Val.has_type, Archi.ptr64, ↓reduceIte]

private theorem valNegr_well_typed (v : val) :
    Val.has_type (valNegr v) Tlong := by
  cases v <;> simp only [valNegr, Val.has_type]

private theorem valMull_well_typed (v₁ v₂ : val) :
    Val.has_type (valMull v₁ v₂) Tlong := by
  cases v₁ <;> cases v₂ <;> simp only [valMull, Val.has_type]

private theorem addl_well_typed (v₁ v₂ : val) :
    Val.has_type (Val.addl v₁ v₂) Tlong := by
  cases v₁ <;> cases v₂ <;>
    simp only [Val.addl, Val.has_type, Archi.ptr64, ↓reduceIte]

private theorem subl_well_typed (v₁ v₂ : val) :
    Val.has_type (Val.subl v₁ v₂) Tlong := by
  cases v₁ <;> cases v₂ <;>
    simp only [Val.subl, Val.has_type, Archi.ptr64, ↓reduceIte]

private theorem valDivls_well_typed (v₁ v₂ v : val)
    (H : valDivls v₁ v₂ = some v) :
    Val.has_type v Tlong := by
  cases v₁ <;> cases v₂ <;> simp only [valDivls] at H <;>
    try contradiction
  rename_i n₁ n₂
  split at H
  · contradiction
  · exact Option.some.inj H ▸ trivial

private theorem valModls_well_typed (v₁ v₂ v : val)
    (H : valModls v₁ v₂ = some v) :
    Val.has_type v Tlong := by
  cases v₁ <;> cases v₂ <;> simp only [valModls] at H <;>
    try contradiction
  rename_i n₁ n₂
  split at H
  · contradiction
  · exact Option.some.inj H ▸ trivial

private theorem valDivlu_well_typed (v₁ v₂ v : val)
    (H : valDivlu v₁ v₂ = some v) :
    Val.has_type v Tlong := by
  cases v₁ <;> cases v₂ <;> simp only [valDivlu] at H <;>
    try contradiction
  rename_i n₁ n₂
  split at H
  · contradiction
  · exact Option.some.inj H ▸ trivial

private theorem valModlu_well_typed (v₁ v₂ v : val)
    (H : valModlu v₁ v₂ = some v) :
    Val.has_type v Tlong := by
  cases v₁ <;> cases v₂ <;> simp only [valModlu] at H <;>
    try contradiction
  rename_i n₁ n₂
  split at H
  · contradiction
  · exact Option.some.inj H ▸ trivial

private theorem valShll_well_typed (v₁ v₂ : val) :
    Val.has_type (valShll v₁ v₂) Tlong := by
  cases v₁ <;> cases v₂ <;> simp only [valShll]
  all_goals try trivial
  rename_i n₁ n₂
  split <;> simp only [Val.has_type]

private theorem valShrl_well_typed (v₁ v₂ : val) :
    Val.has_type (valShrl v₁ v₂) Tlong := by
  cases v₁ <;> cases v₂ <;> simp only [valShrl]
  all_goals try trivial
  rename_i n₁ n₂
  split <;> simp only [Val.has_type]

private theorem valShrlu_well_typed (v₁ v₂ : val) :
    Val.has_type (valShrlu v₁ v₂) Tlong := by
  cases v₁ <;> cases v₂ <;> simp only [valShrlu]
  all_goals try trivial
  rename_i n₁ n₂
  split <;> simp only [Val.has_type]

private theorem select_well_typed (t : typ) (vargs : List val) (v : val)
    (SEM : standard_builtin_sem (BI_select t) vargs = some v) :
    Val.has_rettype v (standard_builtin_sig (BI_select t)).sig_res := by
  simp only [standard_builtin_sem, standard_builtin_sig] at SEM ⊢
  split at SEM
  · rename_i n v₁ v₂
    have EQ : Val.normalize (if Int.eq n Int.zero then v₂ else v₁) t = v :=
      Option.some.inj SEM
    rw [← EQ]
    exact normalize_well_typed _ _
  all_goals contradiction

private theorem standard_builtin_result_type (b : standard_builtin)
    (vargs : List val) (v : val)
    (SEM : standard_builtin_sem b vargs = some v) :
    Val.has_rettype v (standard_builtin_sig b).sig_res := by
  cases b with
  | BI_select t =>
      exact select_well_typed t vargs v SEM
  | BI_fabs =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i f
        rw [← Option.some.inj SEM]
        cases f <;> trivial
      all_goals contradiction
  | BI_fabsf =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i f
        rw [← Option.some.inj SEM]
        cases f <;> trivial
      all_goals contradiction
  | BI_fsqrt =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i f
        rw [← Option.some.inj SEM]
        cases f <;> trivial
      all_goals contradiction
  | BI_negl =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁
        rw [← Option.some.inj SEM]
        exact valNegr_well_typed v₁
      all_goals contradiction
  | BI_addl =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        rw [← Option.some.inj SEM]
        exact addl_well_typed v₁ v₂
      all_goals contradiction
  | BI_subl =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        rw [← Option.some.inj SEM]
        exact subl_well_typed v₁ v₂
      all_goals contradiction
  | BI_mull =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        rw [← Option.some.inj SEM]
        exact valMull_well_typed v₁ v₂
      all_goals contradiction
  | BI_i16_bswap =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n
        rw [← Option.some.inj SEM]
        cases n <;> trivial
      all_goals contradiction
  | BI_i32_bswap =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n
        rw [← Option.some.inj SEM]
        cases n <;> trivial
      all_goals contradiction
  | BI_i64_bswap =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n
        rw [← Option.some.inj SEM]
        cases n <;> trivial
      all_goals contradiction
  | BI_unreachable =>
      simp only [standard_builtin_sem] at SEM
      contradiction
  | BI_i64_umulh =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n₁ n₂
        rw [← Option.some.inj SEM]
        cases n₁ <;> cases n₂ <;> trivial
      all_goals contradiction
  | BI_i64_smulh =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n₁ n₂
        rw [← Option.some.inj SEM]
        cases n₁ <;> cases n₂ <;> trivial
      all_goals contradiction
  | BI_i64_sdiv =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        exact valDivls_well_typed v₁ v₂ v SEM
      all_goals contradiction
  | BI_i64_udiv =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        exact valDivlu_well_typed v₁ v₂ v SEM
      all_goals contradiction
  | BI_i64_smod =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        exact valModls_well_typed v₁ v₂ v SEM
      all_goals contradiction
  | BI_i64_umod =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        exact valModlu_well_typed v₁ v₂ v SEM
      all_goals contradiction
  | BI_i64_shl =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        rw [← Option.some.inj SEM]
        exact valShll_well_typed v₁ v₂
      all_goals contradiction
  | BI_i64_shr =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        rw [← Option.some.inj SEM]
        exact valShrlu_well_typed v₁ v₂
      all_goals contradiction
  | BI_i64_sar =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁ v₂
        rw [← Option.some.inj SEM]
        exact valShrl_well_typed v₁ v₂
      all_goals contradiction
  | BI_i64_dtos =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁
        cases v₁ <;> simp only at SEM
        all_goals try contradiction
        rename_i f
        cases HCONV : Float.to_long f with
        | none => simp only [HCONV, Option.map_none] at SEM; contradiction
        | some n =>
            simp only [HCONV, Option.map_some] at SEM
            rw [← Option.some.inj SEM]
            trivial
      all_goals contradiction
  | BI_i64_dtou =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i v₁
        cases v₁ <;> simp only at SEM
        all_goals try contradiction
        rename_i f
        cases HCONV : Float.to_longu f with
        | none => simp only [HCONV, Option.map_none] at SEM; contradiction
        | some n =>
            simp only [HCONV, Option.map_some] at SEM
            rw [← Option.some.inj SEM]
            trivial
      all_goals contradiction
  | BI_i64_stod =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n
        rw [← Option.some.inj SEM]
        cases n <;> trivial
      all_goals contradiction
  | BI_i64_utod =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n
        rw [← Option.some.inj SEM]
        cases n <;> trivial
      all_goals contradiction
  | BI_i64_stof =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n
        rw [← Option.some.inj SEM]
        cases n <;> trivial
      all_goals contradiction
  | BI_i64_utof =>
      simp only [standard_builtin_sem] at SEM
      simp only [standard_builtin_sig]
      split at SEM
      · rename_i n
        rw [← Option.some.inj SEM]
        cases n <;> trivial
      all_goals contradiction

private theorem platform_builtin_value_well_typed (b : platform_builtin)
    (v₁ v₂ : val) :
    Val.has_type
      (match v₁, v₂ with
      | Vfloat f₁, Vfloat f₂ =>
          match b, Float.compare f₁ f₂ with
          | BI_fmin, some .eq | BI_fmin, some .lt => Vfloat f₁
          | BI_fmin, some .gt | BI_fmin, none => Vfloat f₂
          | BI_fmax, some .eq | BI_fmax, some .gt => Vfloat f₁
          | BI_fmax, some .lt | BI_fmax, none => Vfloat f₂
      | _, _ => Vundef) Tfloat := by
  cases v₁ <;> cases v₂ <;> simp only [Val.has_type]
  rename_i f₁ f₂
  cases b <;> cases HCMP : Float.compare f₁ f₂ with
  | none => simp only
  | some c => cases c <;> simp only

private theorem platform_builtin_result_type (b : platform_builtin)
    (vargs : List val) (v : val)
    (SEM : platform_builtin_sem b vargs = some v) :
    Val.has_rettype v (platform_builtin_sig b).sig_res := by
  simp only [platform_builtin_sem] at SEM
  simp only [platform_builtin_sig]
  split at SEM
  · rename_i v₁ v₂
    rw [← Option.some.inj SEM]
    exact platform_builtin_value_well_typed b v₁ v₂
  · contradiction

theorem builtin_function_sem_well_typed (bf : builtin_function)
    (vargs : List val) :
    val_opt_has_rettype (builtin_function_sem bf vargs)
      (builtin_function_sig bf).sig_res := by
  cases HSEM : builtin_function_sem bf vargs with
  | none => trivial
  | some v =>
      cases bf with
      | BI_standard b =>
          exact standard_builtin_result_type b vargs v HSEM
      | BI_platform b =>
          exact platform_builtin_result_type b vargs v HSEM

private def builtin_v1_sem (f : val → Option val) : List val → Option val
  | [v] => f v
  | _ => none

private def builtin_v2_sem (f : val → val → Option val) : List val → Option val
  | [v₁, v₂] => f v₁ v₂
  | _ => none

private theorem inject_v1p (j : meminj) (f : val → Option val)
    (INJECT : ∀ v v', Val.inject j v v' →
      val_opt_inject j (f v) (f v'))
    (vl vl' : List val) (INJECTS : Val.inject_list j vl vl') :
    val_opt_inject j (builtin_v1_sem f vl) (builtin_v1_sem f vl') := by
  cases INJECTS with
  | inject_list_nil => trivial
  | inject_list_cons v v' vl vl' INJECT_HEAD INJECT_TAIL =>
      cases INJECT_TAIL with
      | inject_list_nil => exact INJECT v v' INJECT_HEAD
      | inject_list_cons => trivial

private theorem inject_v2p (j : meminj) (f : val → val → Option val)
    (INJECT : ∀ v₁ v₁' v₂ v₂', Val.inject j v₁ v₁' →
      Val.inject j v₂ v₂' → val_opt_inject j (f v₁ v₂) (f v₁' v₂'))
    (vl vl' : List val) (INJECTS : Val.inject_list j vl vl') :
    val_opt_inject j (builtin_v2_sem f vl) (builtin_v2_sem f vl') := by
  cases INJECTS with
  | inject_list_nil => trivial
  | inject_list_cons v₁ v₁' vl vl' INJECT₁ INJECTS₁ =>
      cases INJECTS₁ with
      | inject_list_nil => trivial
      | inject_list_cons v₂ v₂' vl vl' INJECT₂ INJECTS₂ =>
          cases INJECTS₂ with
          | inject_list_nil =>
              exact INJECT v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
          | inject_list_cons => trivial

private theorem inject_some (j : meminj) (v v' : val)
    (INJECT : Val.inject j v v') :
    val_opt_inject j (some v) (some v') := INJECT

private theorem valNegr_inject (j : meminj) (v v' : val)
    (INJECT : Val.inject j v v') :
    Val.inject j (valNegr v) (valNegr v') := by
  cases INJECT <;> simp only [valNegr]
  all_goals first | exact Val.inject_long _ | exact Val.val_inject_undef _

private theorem valMull_inject (j : meminj) (v₁ v₁' v₂ v₂' : val)
    (INJECT₁ : Val.inject j v₁ v₁') (INJECT₂ : Val.inject j v₂ v₂') :
    Val.inject j (valMull v₁ v₂) (valMull v₁' v₂') := by
  cases INJECT₁ <;> cases INJECT₂ <;> simp only [valMull]
  all_goals first | exact Val.inject_long _ | exact Val.val_inject_undef _

private theorem valDivls_inject (j : meminj) (v₁ v₁' v₂ v₂' : val)
    (INJECT₁ : Val.inject j v₁ v₁') (INJECT₂ : Val.inject j v₂ v₂') :
    val_opt_inject j (valDivls v₁ v₂) (valDivls v₁' v₂') := by
  cases INJECT₁ <;> cases INJECT₂ <;> simp only [valDivls]
  all_goals try trivial
  split
  · trivial
  · exact Val.inject_long _

private theorem valDivlu_inject (j : meminj) (v₁ v₁' v₂ v₂' : val)
    (INJECT₁ : Val.inject j v₁ v₁') (INJECT₂ : Val.inject j v₂ v₂') :
    val_opt_inject j (valDivlu v₁ v₂) (valDivlu v₁' v₂') := by
  cases INJECT₁ <;> cases INJECT₂ <;> simp only [valDivlu]
  all_goals try trivial
  split
  · trivial
  · exact Val.inject_long _

private theorem valModls_inject (j : meminj) (v₁ v₁' v₂ v₂' : val)
    (INJECT₁ : Val.inject j v₁ v₁') (INJECT₂ : Val.inject j v₂ v₂') :
    val_opt_inject j (valModls v₁ v₂) (valModls v₁' v₂') := by
  cases INJECT₁ <;> cases INJECT₂ <;> simp only [valModls]
  all_goals try trivial
  split
  · trivial
  · exact Val.inject_long _

private theorem valModlu_inject (j : meminj) (v₁ v₁' v₂ v₂' : val)
    (INJECT₁ : Val.inject j v₁ v₁') (INJECT₂ : Val.inject j v₂ v₂') :
    val_opt_inject j (valModlu v₁ v₂) (valModlu v₁' v₂') := by
  cases INJECT₁ <;> cases INJECT₂ <;> simp only [valModlu]
  all_goals try trivial
  split
  · trivial
  · exact Val.inject_long _

private theorem valShll_inject (j : meminj) (v₁ v₁' v₂ v₂' : val)
    (INJECT₁ : Val.inject j v₁ v₁') (INJECT₂ : Val.inject j v₂ v₂') :
    Val.inject j (valShll v₁ v₂) (valShll v₁' v₂') := by
  cases INJECT₁ <;> cases INJECT₂ <;> simp only [valShll]
  all_goals try exact Val.val_inject_undef _
  split <;> first | exact Val.inject_long _ | exact Val.val_inject_undef _

private theorem valShrl_inject (j : meminj) (v₁ v₁' v₂ v₂' : val)
    (INJECT₁ : Val.inject j v₁ v₁') (INJECT₂ : Val.inject j v₂ v₂') :
    Val.inject j (valShrl v₁ v₂) (valShrl v₁' v₂') := by
  cases INJECT₁ <;> cases INJECT₂ <;> simp only [valShrl]
  all_goals try exact Val.val_inject_undef _
  split <;> first | exact Val.inject_long _ | exact Val.val_inject_undef _

private theorem valShrlu_inject (j : meminj) (v₁ v₁' v₂ v₂' : val)
    (INJECT₁ : Val.inject j v₁ v₁') (INJECT₂ : Val.inject j v₂ v₂') :
    Val.inject j (valShrlu v₁ v₂) (valShrlu v₁' v₂') := by
  cases INJECT₁ <;> cases INJECT₂ <;> simp only [valShrlu]
  all_goals try exact Val.val_inject_undef _
  split <;> first | exact Val.inject_long _ | exact Val.val_inject_undef _

private theorem standard_select_inject (j : meminj) (t : typ)
    (vl vl' : List val) (INJECTS : Val.inject_list j vl vl') :
    val_opt_inject j (standard_builtin_sem (BI_select t) vl)
      (standard_builtin_sem (BI_select t) vl') := by
  cases INJECTS with
  | inject_list_nil => simp [standard_builtin_sem, val_opt_inject]
  | inject_list_cons c c' vl vl' INJECTc INJECTS₁ =>
      cases INJECTS₁ with
      | inject_list_nil => simp [standard_builtin_sem, val_opt_inject]
      | inject_list_cons v₁ v₁' vl vl' INJECT₁ INJECTS₂ =>
          cases INJECTS₂ with
          | inject_list_nil => simp [standard_builtin_sem, val_opt_inject]
          | inject_list_cons v₂ v₂' vl vl' INJECT₂ INJECTS₃ =>
              cases INJECTS₃ with
              | inject_list_cons => simp [standard_builtin_sem, val_opt_inject]
              | inject_list_nil =>
                  cases INJECTc with
                  | inject_int n =>
                      simp only [standard_builtin_sem, val_opt_inject]
                      split
                      · exact Val.normalize_inject j v₂ v₂' t INJECT₂
                      · exact Val.normalize_inject j v₁ v₁' t INJECT₁
                  | inject_long => simp [standard_builtin_sem, val_opt_inject]
                  | inject_float => simp [standard_builtin_sem, val_opt_inject]
                  | inject_single => simp [standard_builtin_sem, val_opt_inject]
                  | inject_ptr => simp [standard_builtin_sem, val_opt_inject]
                  | val_inject_undef => simp [standard_builtin_sem, val_opt_inject]

private theorem val_opt_inject_long_refl (j : meminj) (ov : Option int64) :
    val_opt_inject j (ov.map Vlong) (ov.map Vlong) := by
  cases ov with
  | none => trivial
  | some i => exact Val.inject_long i

@[rocq_alias bs_inject]
theorem builtin_function_sem_inject (bf : builtin_function) (j : meminj)
    (vl vl' : List val) (INJECTS : Val.inject_list j vl vl') :
    val_opt_inject j (builtin_function_sem bf vl)
      (builtin_function_sem bf vl') := by
  cases bf with
  | BI_standard b =>
      cases b with
      | BI_select t =>
          simpa only [builtin_function_sem] using
            standard_select_inject j t vl vl' INJECTS
      | BI_fabs =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vfloat f => Vfloat (ClightPlus.Float.abs f)
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_float _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_fabsf =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vsingle f => Vsingle (ClightPlus.Float32.abs f)
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_single _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_fsqrt =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vfloat f => Vfloat (ClightPlus.Float.sqrt f)
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_float _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_negl =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j (fun v => some (valNegr v))
              (by
                intro v v' INJECT
                exact inject_some j _ _ (valNegr_inject j v v' INJECT))
              vl vl' INJECTS
      | BI_addl =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j (fun v₁ v₂ => some (Val.addl v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact inject_some j _ _
                  (Val.addl_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂))
              vl vl' INJECTS
      | BI_subl =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j (fun v₁ v₂ => some (Val.subl v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact inject_some j _ _
                  (Val.subl_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂))
              vl vl' INJECTS
      | BI_mull =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j (fun v₁ v₂ => some (valMull v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact inject_some j _ _
                  (valMull_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂))
              vl vl' INJECTS
      | BI_i16_bswap =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vint n => Vint (ClightPlus.Int.repr
                    (reverseBytes 2 (ClightPlus.Int.unsigned n)))
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_int _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_i32_bswap =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vint n => Vint (ClightPlus.Int.repr
                    (reverseBytes 4 (ClightPlus.Int.unsigned n)))
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_int _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_i64_bswap =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vlong n => Vlong (Int64.repr
                    (reverseBytes 8 (Int64.unsigned n)))
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_long _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_unreachable =>
          simp only [builtin_function_sem, standard_builtin_sem,
            val_opt_inject]
      | BI_i64_umulh =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j
              (fun v₁ v₂ => some (match v₁, v₂ with
                | Vlong n₁, Vlong n₂ => Vlong (Int64.mulhu n₁ n₂)
                | _, _ => Vundef))
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                apply inject_some
                cases INJECT₁ <;> cases INJECT₂ <;> simp only
                all_goals first
                  | exact Val.inject_long _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_i64_smulh =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j
              (fun v₁ v₂ => some (match v₁, v₂ with
                | Vlong n₁, Vlong n₂ => Vlong (Int64.mulhs n₁ n₂)
                | _, _ => Vundef))
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                apply inject_some
                cases INJECT₁ <;> cases INJECT₂ <;> simp only
                all_goals first
                  | exact Val.inject_long _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_i64_sdiv =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j valDivls
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact valDivls_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂)
              vl vl' INJECTS
      | BI_i64_udiv =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j valDivlu
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact valDivlu_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂)
              vl vl' INJECTS
      | BI_i64_smod =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j valModls
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact valModls_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂)
              vl vl' INJECTS
      | BI_i64_umod =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j valModlu
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact valModlu_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂)
              vl vl' INJECTS
      | BI_i64_shl =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j (fun v₁ v₂ => some (valShll v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact inject_some j _ _
                  (valShll_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂))
              vl vl' INJECTS
      | BI_i64_shr =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j (fun v₁ v₂ => some (valShrlu v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact inject_some j _ _
                  (valShrlu_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂))
              vl vl' INJECTS
      | BI_i64_sar =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            inject_v2p j (fun v₁ v₂ => some (valShrl v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
                exact inject_some j _ _
                  (valShrl_inject j v₁ v₁' v₂ v₂' INJECT₁ INJECT₂))
              vl vl' INJECTS
      | BI_i64_dtos =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => match v with
                | Vfloat f => (ClightPlus.Float.to_long f).map Vlong
                | _ => none)
              (by
                intro v v' INJECT
                cases INJECT <;> simp only
                all_goals first
                  | exact val_opt_inject_long_refl j _
                  | trivial)
              vl vl' INJECTS
      | BI_i64_dtou =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => match v with
                | Vfloat f => (ClightPlus.Float.to_longu f).map Vlong
                | _ => none)
              (by
                intro v v' INJECT
                cases INJECT <;> simp only
                all_goals first
                  | exact val_opt_inject_long_refl j _
                  | trivial)
              vl vl' INJECTS
      | BI_i64_stod =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vlong n => Vfloat (ClightPlus.Float.of_long n)
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_float _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_i64_utod =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vlong n => Vfloat (ClightPlus.Float.of_longu n)
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_float _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_i64_stof =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vlong n => Vsingle (ClightPlus.Float32.of_long n)
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_single _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
      | BI_i64_utof =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            inject_v1p j
              (fun v => some (match v with
                | Vlong n => Vsingle (ClightPlus.Float32.of_longu n)
                | _ => Vundef))
              (by
                intro v v' INJECT
                apply inject_some
                cases INJECT <;> simp only
                all_goals first
                  | exact Val.inject_single _
                  | exact Val.val_inject_undef _)
              vl vl' INJECTS
  | BI_platform b =>
      simpa only [builtin_function_sem, platform_builtin_sem,
        builtin_v2_sem] using!
        inject_v2p j
          (fun v₁ v₂ => some <| match v₁, v₂ with
            | Vfloat f₁, Vfloat f₂ =>
                match b, ClightPlus.Float.compare f₁ f₂ with
                | BI_fmin, some .eq | BI_fmin, some .lt => Vfloat f₁
                | BI_fmin, some .gt | BI_fmin, none => Vfloat f₂
                | BI_fmax, some .eq | BI_fmax, some .gt => Vfloat f₁
                | BI_fmax, some .lt | BI_fmax, none => Vfloat f₂
            | _, _ => Vundef)
          (by
            intro v₁ v₁' v₂ v₂' INJECT₁ INJECT₂
            apply inject_some
            cases INJECT₁ <;> cases INJECT₂ <;> simp only
            all_goals try exact Val.val_inject_undef _
            split <;> exact Val.inject_float _)
          vl vl' INJECTS

private theorem bind_v1p (m : Mem.mem) (f : val → Option val)
    (BIND : ∀ v v', val_intptr m v v' → val_opt_binded m (f v) (f v'))
    (vl vl' : List val) (BINDS : val_intptrist m vl vl') :
    val_opt_binded m
      (builtin_v1_sem f vl) (builtin_v1_sem f vl') := by
  cases BINDS with
  | val_intptr_nil => trivial
  | val_intptr_cons v v' vl vl' BIND_HEAD BINDS_TAIL =>
      cases BINDS_TAIL with
      | val_intptr_nil => exact BIND v v' BIND_HEAD
      | val_intptr_cons => trivial

private theorem bind_v2p (m : Mem.mem) (f : val → val → Option val)
    (BIND : ∀ v₁ v₁' v₂ v₂', val_intptr m v₁ v₁' →
      val_intptr m v₂ v₂' → val_opt_binded m (f v₁ v₂) (f v₁' v₂'))
    (vl vl' : List val) (BINDS : val_intptrist m vl vl') :
    val_opt_binded m
      (builtin_v2_sem f vl) (builtin_v2_sem f vl') := by
  cases BINDS with
  | val_intptr_nil => trivial
  | val_intptr_cons v₁ v₁' vl vl' BIND₁ BINDS₁ =>
      cases BINDS₁ with
      | val_intptr_nil => trivial
      | val_intptr_cons v₂ v₂' vl vl' BIND₂ BINDS₂ =>
          cases BINDS₂ with
          | val_intptr_nil => exact BIND v₁ v₁' v₂ v₂' BIND₁ BIND₂
          | val_intptr_cons => trivial

private theorem bind_some (m : Mem.mem) (v v' : val)
    (BIND : val_intptr m v v') :
    val_opt_binded m (some v) (some v') := BIND

private theorem val_opt_binded_refl (m : Mem.mem) (ov : Option val) :
    val_opt_binded m ov ov := by
  cases ov with
  | none => trivial
  | some v => exact val_intptr_refl m v

private theorem valNegr_binded (m : Mem.mem) (v v' : val)
    (BIND : val_intptr m v v') : val_intptr m (valNegr v) (valNegr v') := by
  cases BIND <;> simp only [valNegr]
  all_goals first | exact val_intptr_long _ | exact val_intptr_undef _

private theorem valMull_binded (m : Mem.mem) (v₁ v₁' v₂ v₂' : val)
    (BIND₁ : val_intptr m v₁ v₁') (BIND₂ : val_intptr m v₂ v₂') :
    val_intptr m (valMull v₁ v₂) (valMull v₁' v₂') := by
  cases BIND₁ <;> cases BIND₂ <;> simp only [valMull]
  all_goals first | exact val_intptr_long _ | exact val_intptr_undef _

private theorem valDivls_binded (m : Mem.mem) (v₁ v₁' v₂ v₂' : val)
    (BIND₁ : val_intptr m v₁ v₁') (BIND₂ : val_intptr m v₂ v₂') :
    val_opt_binded m (valDivls v₁ v₂) (valDivls v₁' v₂') := by
  cases BIND₁ <;> cases BIND₂ <;> simp only [valDivls]
  all_goals first | exact val_opt_binded_refl m _ | trivial

private theorem valDivlu_binded (m : Mem.mem) (v₁ v₁' v₂ v₂' : val)
    (BIND₁ : val_intptr m v₁ v₁') (BIND₂ : val_intptr m v₂ v₂') :
    val_opt_binded m (valDivlu v₁ v₂) (valDivlu v₁' v₂') := by
  cases BIND₁ <;> cases BIND₂ <;> simp only [valDivlu]
  all_goals first | exact val_opt_binded_refl m _ | trivial

private theorem valModls_binded (m : Mem.mem) (v₁ v₁' v₂ v₂' : val)
    (BIND₁ : val_intptr m v₁ v₁') (BIND₂ : val_intptr m v₂ v₂') :
    val_opt_binded m (valModls v₁ v₂) (valModls v₁' v₂') := by
  cases BIND₁ <;> cases BIND₂ <;> simp only [valModls]
  all_goals first | exact val_opt_binded_refl m _ | trivial

private theorem valModlu_binded (m : Mem.mem) (v₁ v₁' v₂ v₂' : val)
    (BIND₁ : val_intptr m v₁ v₁') (BIND₂ : val_intptr m v₂ v₂') :
    val_opt_binded m (valModlu v₁ v₂) (valModlu v₁' v₂') := by
  cases BIND₁ <;> cases BIND₂ <;> simp only [valModlu]
  all_goals first | exact val_opt_binded_refl m _ | trivial

private theorem valShll_binded (m : Mem.mem) (v₁ v₁' v₂ v₂' : val)
    (BIND₁ : val_intptr m v₁ v₁') (BIND₂ : val_intptr m v₂ v₂') :
    val_intptr m (valShll v₁ v₂) (valShll v₁' v₂') := by
  cases BIND₁ <;> cases BIND₂ <;> simp only [valShll]
  all_goals try { exact val_intptr_undef _ }
  all_goals split <;>
    first | exact val_intptr_long _ | exact val_intptr_undef _

private theorem valShrl_binded (m : Mem.mem) (v₁ v₁' v₂ v₂' : val)
    (BIND₁ : val_intptr m v₁ v₁') (BIND₂ : val_intptr m v₂ v₂') :
    val_intptr m (valShrl v₁ v₂) (valShrl v₁' v₂') := by
  cases BIND₁ <;> cases BIND₂ <;> simp only [valShrl]
  all_goals try { exact val_intptr_undef _ }
  all_goals split <;>
    first | exact val_intptr_long _ | exact val_intptr_undef _

private theorem valShrlu_binded (m : Mem.mem) (v₁ v₁' v₂ v₂' : val)
    (BIND₁ : val_intptr m v₁ v₁') (BIND₂ : val_intptr m v₂ v₂') :
    val_intptr m (valShrlu v₁ v₂) (valShrlu v₁' v₂') := by
  cases BIND₁ <;> cases BIND₂ <;> simp only [valShrlu]
  all_goals try { exact val_intptr_undef _ }
  all_goals split <;>
    first | exact val_intptr_long _ | exact val_intptr_undef _

private theorem standard_select_binded (m : Mem.mem) (t : typ)
    (vl vl' : List val) (BINDS : val_intptrist m vl vl') :
    val_opt_binded m (standard_builtin_sem (BI_select t) vl)
      (standard_builtin_sem (BI_select t) vl') := by
  cases BINDS with
  | val_intptr_nil =>
      simp only [standard_builtin_sem, val_opt_binded]
  | val_intptr_cons c c' vl vl' BINDc BINDS₁ =>
      cases BINDS₁ with
      | val_intptr_nil =>
          simp only [standard_builtin_sem, val_opt_binded]
      | val_intptr_cons v₁ v₁' vl vl' BIND₁ BINDS₂ =>
          cases BINDS₂ with
          | val_intptr_nil =>
              simp only [standard_builtin_sem, val_opt_binded]
          | val_intptr_cons v₂ v₂' vl vl' BIND₂ BINDS₃ =>
              cases BINDS₃ with
              | val_intptr_cons =>
                  simp only [standard_builtin_sem, val_opt_binded]
              | val_intptr_nil =>
                  cases BINDc with
                  | val_intptr_int n =>
                      simp only [standard_builtin_sem, val_opt_binded]
                      split
                      · exact normalize_binded m v₂ v₂' t BIND₂
                      · exact normalize_binded m v₁ v₁' t BIND₁
                  | val_intptr_undef => trivial
                  | val_intptr_long => trivial
                  | val_intptr_float => trivial
                  | val_intptr_single => trivial
                  | val_intptr_ptr_ptr => trivial
                  | val_intptr_ptr_int => trivial
                  | val_intptr_ptr_long => trivial

@[rocq_alias bs_binded]
theorem builtin_function_sem_binded (bf : builtin_function) (m : Mem.mem)
    (vl vl' : List val) (BINDS : val_intptrist m vl vl') :
    val_opt_binded m (builtin_function_sem bf vl)
      (builtin_function_sem bf vl') := by
  cases bf with
  | BI_standard b =>
      cases b with
      | BI_select t =>
          simpa only [builtin_function_sem] using
            standard_select_binded m t vl vl' BINDS
      | BI_fabs =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vfloat f => Vfloat (ClightPlus.Float.abs f)
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_float _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_fabsf =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vsingle f => Vsingle (ClightPlus.Float32.abs f)
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_single _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_fsqrt =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vfloat f => Vfloat (ClightPlus.Float.sqrt f)
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_float _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_negl =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m (fun v => some (valNegr v))
              (by
                intro v v' BIND
                exact bind_some m _ _ (valNegr_binded m v v' BIND))
              vl vl' BINDS
      | BI_addl =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m (fun v₁ v₂ => some (Val.addl v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact bind_some m _ _
                  (addl_bind m v₁ v₂ v₁' v₂' BIND₁ BIND₂))
              vl vl' BINDS
      | BI_subl =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m (fun v₁ v₂ => some (Val.subl v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact bind_some m _ _
                  (subl_bind m v₁ v₂ v₁' v₂' BIND₁ BIND₂))
              vl vl' BINDS
      | BI_mull =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m (fun v₁ v₂ => some (valMull v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact bind_some m _ _
                  (valMull_binded m v₁ v₁' v₂ v₂' BIND₁ BIND₂))
              vl vl' BINDS
      | BI_i16_bswap =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vint n => Vint (ClightPlus.Int.repr
                    (reverseBytes 2 (ClightPlus.Int.unsigned n)))
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_int _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_i32_bswap =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vint n => Vint (ClightPlus.Int.repr
                    (reverseBytes 4 (ClightPlus.Int.unsigned n)))
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_int _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_i64_bswap =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vlong n => Vlong (Int64.repr
                    (reverseBytes 8 (Int64.unsigned n)))
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_long _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_unreachable =>
          simp only [builtin_function_sem, standard_builtin_sem,
            val_opt_binded]
      | BI_i64_umulh =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m
              (fun v₁ v₂ => some (match v₁, v₂ with
                | Vlong n₁, Vlong n₂ => Vlong (Int64.mulhu n₁ n₂)
                | _, _ => Vundef))
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                apply bind_some
                cases BIND₁ <;> cases BIND₂ <;> simp only
                all_goals first
                  | exact val_intptr_long _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_i64_smulh =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m
              (fun v₁ v₂ => some (match v₁, v₂ with
                | Vlong n₁, Vlong n₂ => Vlong (Int64.mulhs n₁ n₂)
                | _, _ => Vundef))
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                apply bind_some
                cases BIND₁ <;> cases BIND₂ <;> simp only
                all_goals first
                  | exact val_intptr_long _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_i64_sdiv =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m valDivls
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact valDivls_binded m v₁ v₁' v₂ v₂' BIND₁ BIND₂)
              vl vl' BINDS
      | BI_i64_udiv =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m valDivlu
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact valDivlu_binded m v₁ v₁' v₂ v₂' BIND₁ BIND₂)
              vl vl' BINDS
      | BI_i64_smod =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m valModls
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact valModls_binded m v₁ v₁' v₂ v₂' BIND₁ BIND₂)
              vl vl' BINDS
      | BI_i64_umod =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m valModlu
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact valModlu_binded m v₁ v₁' v₂ v₂' BIND₁ BIND₂)
              vl vl' BINDS
      | BI_i64_shl =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m (fun v₁ v₂ => some (valShll v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact bind_some m _ _
                  (valShll_binded m v₁ v₁' v₂ v₂' BIND₁ BIND₂))
              vl vl' BINDS
      | BI_i64_shr =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m (fun v₁ v₂ => some (valShrlu v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact bind_some m _ _
                  (valShrlu_binded m v₁ v₁' v₂ v₂' BIND₁ BIND₂))
              vl vl' BINDS
      | BI_i64_sar =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v2_sem] using!
            bind_v2p m (fun v₁ v₂ => some (valShrl v₁ v₂))
              (by
                intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
                exact bind_some m _ _
                  (valShrl_binded m v₁ v₁' v₂ v₂' BIND₁ BIND₂))
              vl vl' BINDS
      | BI_i64_dtos =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => match v with
                | Vfloat f => (ClightPlus.Float.to_long f).map Vlong
                | _ => none)
              (by
                intro v v' BIND
                cases BIND <;> simp only
                all_goals first | exact val_opt_binded_refl m _ | trivial)
              vl vl' BINDS
      | BI_i64_dtou =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => match v with
                | Vfloat f => (ClightPlus.Float.to_longu f).map Vlong
                | _ => none)
              (by
                intro v v' BIND
                cases BIND <;> simp only
                all_goals first | exact val_opt_binded_refl m _ | trivial)
              vl vl' BINDS
      | BI_i64_stod =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vlong n => Vfloat (ClightPlus.Float.of_long n)
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_float _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_i64_utod =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vlong n => Vfloat (ClightPlus.Float.of_longu n)
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_float _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_i64_stof =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vlong n => Vsingle (ClightPlus.Float32.of_long n)
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_single _
                  | exact val_intptr_undef _)
              vl vl' BINDS
      | BI_i64_utof =>
          simpa only [builtin_function_sem, standard_builtin_sem,
            builtin_v1_sem] using!
            bind_v1p m
              (fun v => some (match v with
                | Vlong n => Vsingle (ClightPlus.Float32.of_longu n)
                | _ => Vundef))
              (by
                intro v v' BIND
                apply bind_some
                cases BIND <;> simp only
                all_goals first
                  | exact val_intptr_single _
                  | exact val_intptr_undef _)
              vl vl' BINDS
  | BI_platform b =>
      simpa only [builtin_function_sem, platform_builtin_sem,
        builtin_v2_sem] using!
        bind_v2p m
          (fun v₁ v₂ => some <| match v₁, v₂ with
            | Vfloat f₁, Vfloat f₂ =>
                match b, ClightPlus.Float.compare f₁ f₂ with
                | BI_fmin, some .eq | BI_fmin, some .lt => Vfloat f₁
                | BI_fmin, some .gt | BI_fmin, none => Vfloat f₂
                | BI_fmax, some .eq | BI_fmax, some .gt => Vfloat f₁
                | BI_fmax, some .lt | BI_fmax, none => Vfloat f₂
            | _, _ => Vundef)
          (by
            intro v₁ v₁' v₂ v₂' BIND₁ BIND₂
            apply bind_some
            cases BIND₁ <;> cases BIND₂ <;> simp only
            all_goals try { exact val_intptr_undef _ }
            exact val_intptr_refl m _)
          vl vl' BINDS

@[rocq_alias lookup_builtin_function]
def lookup_builtin_function (name : String) (sg : signature) : Option builtin_function :=
  match lookup_builtin standard_builtin_sig name sg standard_builtin_table with
  | some b => some (BI_standard b)
  | none =>
      match lookup_builtin platform_builtin_sig name sg platform_builtin_table with
      | some b => some (BI_platform b)
      | none => none

@[rocq_alias lookup_builtin_sig]
theorem lookup_builtin_sig {A : Type} (sig_of : A → signature)
    (name : String) (sg : signature) (b : A)
    (l : List (String × A))
    (H : lookup_builtin sig_of name sg l = some b) :
    sig_of b = sg := by
  induction l with
  | nil => contradiction
  | cons head l IH =>
      rcases head with ⟨n, b'⟩
      simp only [lookup_builtin] at H
      split at H
      · rename_i HEQ
        have HB : b' = b := Option.some.inj H
        subst b
        simp only [Bool.and_eq_true] at HEQ
        exact (of_decide_eq_true HEQ.2).symm
      · exact IH H

@[rocq_alias lookup_builtin_function_sig]
theorem lookup_builtin_function_sig (name : String) (sg : signature)
    (b : builtin_function)
    (H : lookup_builtin_function name sg = some b) :
    builtin_function_sig b = sg := by
  unfold lookup_builtin_function at H
  split at H
  · rename_i bs HLOOKUP
    have HB : BI_standard bs = b := Option.some.inj H
    rw [← HB]
    exact lookup_builtin_sig standard_builtin_sig name sg bs
      standard_builtin_table HLOOKUP
  · split at H
    · rename_i bp HLOOKUP
      have HB : BI_platform bp = b := Option.some.inj H
      rw [← HB]
      exact lookup_builtin_sig platform_builtin_sig name sg bp
        platform_builtin_table HLOOKUP
    · contradiction

end ClightPlus
