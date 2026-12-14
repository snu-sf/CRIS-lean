/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Globalenvs
public import ClightPlus.CompCert.Builtins
public import ClightPlus.CompCert.IntPtrRel
public import Mathlib.Data.PFunctor.Univariate.M
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert observable events

Dependency slice of `CompCert-intptr/common/Events.v` used by ClightPlus.
-/

namespace ClightPlus

@[rocq_alias Forall3]
inductive Forall3 {A B C : Type} (P : A → B → C → Prop) :
    List A → List B → List C → Prop where
  | Forall3_nil : Forall3 P [] [] []
  | Forall3_cons (x : A) (y : B) (z : C) (l : List A) (k : List B) (k' : List C) :
      P x y z → Forall3 P l k k' → Forall3 P (x :: l) (y :: k) (z :: k')

@[rocq_alias eventval]
inductive eventval : Type where
  | EVint (i : int)
  | EVlong (i : int64)
  | EVfloat (f : float)
  | EVsingle (f : float32)
  | EVptr_global (id : ident) (ofs : ptrofs)
  deriving DecidableEq

export eventval (EVint EVlong EVfloat EVsingle EVptr_global)

@[rocq_alias event]
inductive event : Type where
  | Event_pterm
  | Event_syscall (name : String) (args : List eventval) (res : eventval)
  | Event_vload (chunk : memory_chunk) (id : ident) (ofs : ptrofs) (res : eventval)
  | Event_vstore (chunk : memory_chunk) (id : ident) (ofs : ptrofs) (arg : eventval)
  | Event_annot (text : String) (args : List eventval)
  deriving DecidableEq

export event (Event_pterm Event_syscall Event_vload Event_vstore Event_annot)

/-! ## Events and traces -/

@[rocq_alias trace]
abbrev trace : Type := List event

@[rocq_alias E0]
def E0 : trace := []

@[rocq_alias Eapp]
def Eapp (t1 t2 : trace) : trace := t1 ++ t2

namespace traceinf

inductive Shape : Type where
  | cons (ev : event)

def Children : Shape → Type
  | .cons _ => PUnit

def P : PFunctor := ⟨Shape, Children⟩

end traceinf

/-- Lean representation of Coq's coinductive infinite event trace. -/
@[rocq_alias traceinf]
abbrev traceinf : Type := traceinf.P.M

@[rocq_alias Econsinf]
def Econsinf (ev : event) (T : traceinf) : traceinf :=
  PFunctor.M.mk ⟨traceinf.Shape.cons ev, fun _ => T⟩

namespace traceinf

def observe (T : traceinf) : event × traceinf :=
  match PFunctor.M.dest T with
  | ⟨.cons ev, children⟩ => (ev, children PUnit.unit)

@[simp]
theorem observe_Econsinf (ev : event) (T : traceinf) :
    observe (Econsinf ev T) = (ev, T) := by
  rfl

theorem eta (T : traceinf) :
    T = Econsinf (observe T).1 (observe T).2 := by
  rw [← PFunctor.M.mk_dest T]
  rcases PFunctor.M.dest T with ⟨shape, children⟩
  cases shape
  rfl

theorem exists_eq_Econsinf (T : traceinf) :
    ∃ ev T', T = Econsinf ev T' := by
  exact ⟨(observe T).1, (observe T).2, eta T⟩

end traceinf

theorem Econsinf_injective {ev1 ev2 : event} {T1 T2 : traceinf}
    (H : Econsinf ev1 T1 = Econsinf ev2 T2) : ev1 = ev2 ∧ T1 = T2 := by
  have HOBS := congrArg traceinf.observe H
  simpa only [traceinf.observe_Econsinf, Prod.mk.injEq] using HOBS

@[rocq_alias Eappinf]
def Eappinf : trace → traceinf → traceinf
  | [], T => T
  | ev :: t, T => Econsinf ev (Eappinf t T)

infixr:60 " ** " => Eapp
infixr:60 " *** " => Eappinf

/-! ## Infinite concatenations of nonempty finite traces -/

namespace traceinf'

def Segment : Type := {t : trace // t ≠ E0}

def P : PFunctor := ⟨Segment, fun _ => PUnit⟩

end traceinf'

/-- Lean representation of Coq's coinductive `traceinf'`. -/
@[rocq_alias traceinf']
abbrev traceinf' : Type := traceinf'.P.M

namespace traceinf'

structure View where
  trace : ClightPlus.trace
  nonempty : trace ≠ E0
  next : ClightPlus.traceinf'

end traceinf'

@[rocq_alias Econsinf']
def Econsinf' (t : trace) (T : traceinf') (NE : t ≠ E0) : traceinf' :=
  PFunctor.M.mk ⟨⟨t, NE⟩, fun _ => T⟩

def observe_traceinf' (T : traceinf') : traceinf'.View :=
  match PFunctor.M.dest T with
  | ⟨segment, children⟩ =>
      ⟨segment.1, segment.2, children PUnit.unit⟩

@[rocq_alias split_traceinf']
def split_traceinf' (t : trace) (T : traceinf') (NE : t ≠ E0) :
    event × traceinf' :=
  match t with
  | [] => False.elim (NE rfl)
  | [e] => (e, T)
  | e :: e' :: tl =>
      (e, Econsinf' (e' :: tl) T (by
        intro H
        cases H))

def next_traceinf' (T : traceinf') : event × traceinf' :=
  let observed := observe_traceinf' T
  split_traceinf' observed.trace observed.next observed.nonempty

@[rocq_alias traceinf_of_traceinf']
def traceinf_of_traceinf' (T : traceinf') : traceinf :=
  PFunctor.M.corec
    (fun T =>
      let next := next_traceinf' T
      ⟨traceinf.Shape.cons next.1, fun _ => next.2⟩)
    T

theorem traceinf_of_traceinf'_unfold (T : traceinf') :
    traceinf_of_traceinf' T =
      Econsinf (next_traceinf' T).1
        (traceinf_of_traceinf' (next_traceinf' T).2) := by
  rw [← PFunctor.M.mk_dest (traceinf_of_traceinf' T)]
  unfold traceinf_of_traceinf' Econsinf
  apply congrArg PFunctor.M.mk
  rw [PFunctor.M.dest_corec]
  rfl

@[rocq_alias unroll_traceinf']
theorem unroll_traceinf' (T : traceinf') :
    T = Econsinf' (observe_traceinf' T).trace
      (observe_traceinf' T).next (observe_traceinf' T).nonempty := by
  rw [← PFunctor.M.mk_dest T]
  rcases HDEST : PFunctor.M.dest T with ⟨segment, children⟩
  rcases segment with ⟨t, NE⟩
  rfl

@[rocq_alias unroll_traceinf]
theorem unroll_traceinf (T : traceinf) :
    T = Econsinf (traceinf.observe T).1 (traceinf.observe T).2 :=
  traceinf.eta T

@[rocq_alias traceinf_traceinf'_app]
theorem traceinf_traceinf'_app (t : trace) (T : traceinf')
    (NE : t ≠ E0) :
    traceinf_of_traceinf' (Econsinf' t T NE) =
      t *** traceinf_of_traceinf' T := by
  induction t with
  | nil => exact (NE rfl).elim
  | cons e tl IH =>
      cases tl with
      | nil =>
          rw [traceinf_of_traceinf'_unfold]
          rfl
      | cons e' tl =>
          rw [traceinf_of_traceinf'_unfold]
          have NE' : e' :: tl ≠ E0 := by
            intro H
            cases H
          change Econsinf e
              (traceinf_of_traceinf' (Econsinf' (e' :: tl) T NE')) =
            Econsinf e ((e' :: tl) *** traceinf_of_traceinf' T)
          apply congrArg (Econsinf e)
          exact IH NE'

@[rocq_alias E0_left]
theorem E0_left (t : trace) : E0 ** t = t := by
  rfl

theorem Eapp_cons (ev : event) (t1 t2 : trace) :
    (ev :: t1) ** t2 = ev :: (t1 ** t2) := by
  rfl

@[rocq_alias E0_right]
theorem E0_right (t : trace) : t ** E0 = t := by
  exact List.append_nil t

@[rocq_alias Eapp_assoc]
theorem Eapp_assoc (t1 t2 t3 : trace) :
    (t1 ** t2) ** t3 = t1 ** (t2 ** t3) := by
  exact List.append_assoc t1 t2 t3

@[rocq_alias Eapp_E0_inv]
theorem Eapp_E0_inv (t1 t2 : trace) (H : t1 ** t2 = E0) :
    t1 = E0 ∧ t2 = E0 := by
  exact List.append_eq_nil_iff.mp H

@[rocq_alias E0_left_inf]
theorem E0_left_inf (T : traceinf) : E0 *** T = T := by
  rfl

@[rocq_alias Eappinf_assoc]
theorem Eappinf_assoc (t1 t2 : trace) (T : traceinf) :
    (t1 ** t2) *** T = t1 *** (t2 *** T) := by
  induction t1 with
  | nil => rfl
  | cons ev t1 IH =>
      change Econsinf ev ((t1 ** t2) *** T) =
        Econsinf ev (t1 *** (t2 *** T))
      rw [IH]

/- `PFunctor.M` has extensional equality, so equality is precisely the
   bisimilarity relation that is separate from equality for Coq coinductives. -/
@[rocq_alias traceinf_sim]
def traceinf_sim (T1 T2 : traceinf) : Prop := T1 = T2

@[rocq_alias traceinf_sim_cons]
theorem traceinf_sim_cons (e : event) (T1 T2 : traceinf)
    (SIM : traceinf_sim T1 T2) :
    traceinf_sim (Econsinf e T1) (Econsinf e T2) := by
  unfold traceinf_sim at SIM ⊢
  exact congrArg (Econsinf e) SIM

@[rocq_alias traceinf_sim_refl]
theorem traceinf_sim_refl (T : traceinf) : traceinf_sim T T := by
  unfold traceinf_sim
  rfl

@[rocq_alias traceinf_sim_sym]
theorem traceinf_sim_sym (T1 T2 : traceinf)
    (SIM : traceinf_sim T1 T2) : traceinf_sim T2 T1 := by
  unfold traceinf_sim at SIM ⊢
  exact SIM.symm

@[rocq_alias traceinf_sim_trans]
theorem traceinf_sim_trans (T1 T2 T3 : traceinf)
    (SIM12 : traceinf_sim T1 T2) (SIM23 : traceinf_sim T2 T3) :
    traceinf_sim T1 T3 := by
  unfold traceinf_sim at SIM12 SIM23 ⊢
  exact SIM12.trans SIM23

@[rocq_alias traceinf_sim']
def traceinf_sim' (T1 T2 : traceinf) : Prop := T1 = T2

@[rocq_alias traceinf_sim'_cons]
theorem traceinf_sim'_cons (t : trace) (T1 T2 : traceinf)
    (_NE : t ≠ E0) (SIM : traceinf_sim' T1 T2) :
    traceinf_sim' (t *** T1) (t *** T2) := by
  unfold traceinf_sim' at SIM ⊢
  exact congrArg (Eappinf t) SIM

@[rocq_alias traceinf_sim'_sim]
theorem traceinf_sim'_sim (T1 T2 : traceinf)
    (SIM : traceinf_sim' T1 T2) : traceinf_sim T1 T2 := by
  unfold traceinf_sim' at SIM
  unfold traceinf_sim
  exact SIM

/-! ## Prefixes and partial-termination events -/

@[rocq_alias trace_prefix]
def trace_prefix (t1 t2 : trace) : Prop :=
  ∃ t3, t2 = t1 ** t3

@[rocq_alias traceinf_prefix]
def traceinf_prefix (t1 : trace) (T2 : traceinf) : Prop :=
  ∃ T3, T2 = t1 *** T3

@[rocq_alias trace_prefix_app]
theorem trace_prefix_app (t1 t2 t : trace)
    (H : trace_prefix t1 t2) :
    trace_prefix (t ** t1) (t ** t2) := by
  rcases H with ⟨t3, rfl⟩
  exact ⟨t3, (Eapp_assoc t t1 t3).symm⟩

@[rocq_alias traceinf_prefix_app]
theorem traceinf_prefix_app (t1 t : trace) (T2 : traceinf)
    (H : traceinf_prefix t1 T2) :
    traceinf_prefix (t ** t1) (t *** T2) := by
  rcases H with ⟨T3, rfl⟩
  exact ⟨T3, (Eappinf_assoc t t1 T3).symm⟩

@[rocq_alias trace_intact]
def trace_intact (tr : trace) : Prop :=
  Event_pterm ∉ tr

@[rocq_alias trace_intact_E0]
theorem trace_intact_E0 : trace_intact E0 := by
  exact List.not_mem_nil

@[rocq_alias trace_intact_app]
theorem trace_intact_app (t0 t1 : trace)
    (INTACT0 : trace_intact t0) (INTACT1 : trace_intact t1) :
    trace_intact (t0 ** t1) := by
  intro H
  rcases List.mem_append.mp H with H | H
  · exact INTACT0 H
  · exact INTACT1 H

@[rocq_alias trace_intact_app_rev]
theorem trace_intact_app_rev (t0 t1 : trace)
    (INTACT : trace_intact (t0 ** t1)) :
    trace_intact t0 ∧ trace_intact t1 := by
  constructor
  · intro H
    exact INTACT (List.mem_append_left t1 H)
  · intro H
    exact INTACT (List.mem_append_right t0 H)

@[rocq_alias trace_cut_pterm]
def trace_cut_pterm : trace → trace
  | [] => []
  | Event_pterm :: _ => []
  | hd :: tl => hd :: trace_cut_pterm tl

@[rocq_alias trace_cut_pterm_intact]
theorem trace_cut_pterm_intact (t : trace) :
    trace_intact (trace_cut_pterm t) := by
  induction t with
  | nil => exact List.not_mem_nil
  | cons hd tl IH =>
      cases hd <;> simp only [trace_cut_pterm]
      · exact List.not_mem_nil
      all_goals simpa [trace_intact] using IH

@[rocq_alias trace_cut_pterm_intact_app]
theorem trace_cut_pterm_intact_app (t0 t1 : trace)
    (INTACT : trace_intact t0) :
    trace_cut_pterm (t0 ** t1) = t0 ** trace_cut_pterm t1 := by
  induction t0 with
  | nil => rfl
  | cons hd tl IH =>
      have TAIL : trace_intact tl := by
        intro H
        exact INTACT (List.mem_cons_of_mem hd H)
      cases hd <;> simp only [Eapp, List.cons_append, trace_cut_pterm]
      · exact (INTACT List.mem_cons_self).elim
      all_goals
        congr 1
        exact IH TAIL

@[rocq_alias trace_cut_pterm_pterm_app]
theorem trace_cut_pterm_pterm_app (t0 t1 : trace)
    (PTERM : ¬ trace_intact t0) :
    trace_cut_pterm (t0 ** t1) = trace_cut_pterm t0 := by
  induction t0 with
  | nil =>
      exfalso
      exact PTERM List.not_mem_nil
  | cons hd tl IH =>
      cases hd <;> simp only [Eapp, List.cons_append, trace_cut_pterm]
      all_goals
        congr 1
        apply IH
        simpa [trace_intact] using PTERM

@[rocq_alias trace_cut_pterm_split]
theorem trace_cut_pterm_split (t : trace) :
    ∃ t1, t = trace_cut_pterm t ** t1 := by
  induction t with
  | nil => exact ⟨[], rfl⟩
  | cons hd tl IH =>
      rcases IH with ⟨t1, IH⟩
      cases hd with
      | Event_pterm => exact ⟨Event_pterm :: tl, rfl⟩
      | Event_syscall name args res =>
          exact ⟨t1, congrArg (List.cons (Event_syscall name args res)) IH⟩
      | Event_vload chunk id ofs res =>
          exact ⟨t1, congrArg (List.cons (Event_vload chunk id ofs res)) IH⟩
      | Event_vstore chunk id ofs arg =>
          exact ⟨t1, congrArg (List.cons (Event_vstore chunk id ofs arg)) IH⟩
      | Event_annot text args =>
          exact ⟨t1, congrArg (List.cons (Event_annot text args)) IH⟩

/-! ## Relating values and event values -/

@[rocq_alias eventval_match]
inductive eventval_match (ge : Senv.t) : eventval → typ → val → Prop where
  | ev_match_int (i : int) :
      eventval_match ge (EVint i) ClightPlus.typ.Tint (Vint i)
  | ev_match_long (i : int64) :
      eventval_match ge (EVlong i) ClightPlus.typ.Tlong (Vlong i)
  | ev_match_float (f : float) :
      eventval_match ge (EVfloat f) ClightPlus.typ.Tfloat (Vfloat f)
  | ev_match_single (f : float32) :
      eventval_match ge (EVsingle f) ClightPlus.typ.Tsingle (Vsingle f)
  | ev_match_ptr (id : ident) (b : block) (ofs : ptrofs)
      (PUBLIC : ge.public_symbol id = true)
      (FIND : ge.find_symbol id = some b) :
      eventval_match ge (EVptr_global id ofs) ClightPlus.Tptr
        (Vptr b ofs)

export eventval_match
  (ev_match_int ev_match_long ev_match_float ev_match_single ev_match_ptr)

@[rocq_alias eventval_list_match]
inductive eventval_list_match (ge : Senv.t) :
    List eventval → List typ → List val → Prop where
  | evl_match_nil : eventval_list_match ge [] [] []
  | evl_match_cons (ev1 : eventval) (evl : List eventval)
      (ty1 : typ) (tyl : List typ) (v1 : val) (vl : List val)
      (HEAD : eventval_match ge ev1 ty1 v1)
      (TAIL : eventval_list_match ge evl tyl vl) :
      eventval_list_match ge (ev1 :: evl) (ty1 :: tyl) (v1 :: vl)

export eventval_list_match (evl_match_nil evl_match_cons)

@[rocq_alias eventval_match_type]
theorem eventval_match_type (ge : Senv.t) (ev : eventval) (ty : typ)
    (v : val) (MATCH : eventval_match ge ev ty v) : Val.has_type v ty := by
  cases MATCH with
  | ev_match_int i => trivial
  | ev_match_long i => trivial
  | ev_match_float f => trivial
  | ev_match_single f => trivial
  | ev_match_ptr id b ofs PUBLIC FIND => exact Val.Vptr_has_type b ofs

@[rocq_alias eventval_list_match_length]
theorem eventval_list_match_length (ge : Senv.t) (evl : List eventval)
    (tyl : List typ) (vl : List val)
    (MATCH : eventval_list_match ge evl tyl vl) :
    vl.length = tyl.length := by
  induction MATCH with
  | evl_match_nil => rfl
  | evl_match_cons ev1 evl ty1 tyl v1 vl HEAD TAIL IH =>
      exact congrArg Nat.succ IH

@[rocq_alias eventval_match_lessdef]
theorem eventval_match_lessdef (ge : Senv.t) (ev : eventval) (ty : typ)
    (v1 v2 : val) (MATCH : eventval_match ge ev ty v1)
    (LESSDEF : Val.lessdef v1 v2) : eventval_match ge ev ty v2 := by
  cases MATCH with
  | ev_match_int i =>
      cases LESSDEF
      exact ev_match_int i
  | ev_match_long i =>
      cases LESSDEF
      exact ev_match_long i
  | ev_match_float f =>
      cases LESSDEF
      exact ev_match_float f
  | ev_match_single f =>
      cases LESSDEF
      exact ev_match_single f
  | ev_match_ptr id b ofs PUBLIC FIND =>
      cases LESSDEF
      exact ev_match_ptr id b ofs PUBLIC FIND

@[rocq_alias eventval_list_match_lessdef]
theorem eventval_list_match_lessdef (ge : Senv.t) (evl : List eventval)
    (tyl : List typ) (vl1 : List val)
    (MATCH : eventval_list_match ge evl tyl vl1) (vl2 : List val)
    (LESSDEF : Val.lessdef_list vl1 vl2) :
    eventval_list_match ge evl tyl vl2 := by
  induction MATCH generalizing vl2 with
  | evl_match_nil =>
      cases LESSDEF
      exact evl_match_nil
  | evl_match_cons ev1 evl ty1 tyl v1 vl HEAD TAIL IH =>
      cases LESSDEF with
      | lessdef_list_cons v1 v2 vl1 vl2 V VL =>
          exact evl_match_cons ev1 evl ty1 tyl v2 vl2
            (eventval_match_lessdef ge ev1 ty1 v1 v2 HEAD V)
            (IH vl2 VL)

@[rocq_alias eventval_match_determ_1]
theorem eventval_match_determ_1 (ge : Senv.t) (ev : eventval) (ty : typ)
    (v1 v2 : val) (MATCH1 : eventval_match ge ev ty v1)
    (MATCH2 : eventval_match ge ev ty v2) : v1 = v2 := by
  cases MATCH1 with
  | ev_match_int i =>
      cases MATCH2
      rfl
  | ev_match_long i =>
      cases MATCH2
      rfl
  | ev_match_float f =>
      cases MATCH2
      rfl
  | ev_match_single f =>
      cases MATCH2
      rfl
  | ev_match_ptr id b1 ofs PUBLIC1 FIND1 =>
      cases MATCH2 with
      | ev_match_ptr _ b2 _ PUBLIC2 FIND2 =>
          have HB : b1 = b2 := Option.some.inj (FIND1.symm.trans FIND2)
          subst b2
          rfl

@[rocq_alias eventval_match_determ_2]
theorem eventval_match_determ_2 (ge : Senv.t) (ev1 ev2 : eventval)
    (ty : typ) (v : val) (MATCH1 : eventval_match ge ev1 ty v)
    (MATCH2 : eventval_match ge ev2 ty v) : ev1 = ev2 := by
  have classify : ∀ (ev : eventval) (ty : typ) (v : val),
      eventval_match ge ev ty v →
      match v with
      | Vundef => False
      | Vint i => ev = EVint i
      | Vlong i => ev = EVlong i
      | Vfloat f => ev = EVfloat f
      | Vsingle f => ev = EVsingle f
      | Vptr b ofs => ∃ id,
          ev = EVptr_global id ofs ∧ ge.find_symbol id = some b := by
    intro ev ty v MATCH
    cases MATCH with
    | ev_match_int i => rfl
    | ev_match_long i => rfl
    | ev_match_float f => rfl
    | ev_match_single f => rfl
    | ev_match_ptr id b ofs PUBLIC FIND => exact ⟨id, rfl, FIND⟩
  have SHAPE1 := classify ev1 ty v MATCH1
  have SHAPE2 := classify ev2 ty v MATCH2
  cases v with
  | Vundef => exact False.elim SHAPE1
  | Vint i => exact SHAPE1.trans SHAPE2.symm
  | Vlong i => exact SHAPE1.trans SHAPE2.symm
  | Vfloat f => exact SHAPE1.trans SHAPE2.symm
  | Vsingle f => exact SHAPE1.trans SHAPE2.symm
  | Vptr b ofs =>
      rcases SHAPE1 with ⟨id1, EQ1, FIND1⟩
      rcases SHAPE2 with ⟨id2, EQ2, FIND2⟩
      have HID : id1 = id2 :=
        ge.find_symbol_injective id1 id2 b FIND1 FIND2
      calc
        ev1 = EVptr_global id1 ofs := EQ1
        _ = EVptr_global id2 ofs := congrArg (fun id => EVptr_global id ofs) HID
        _ = ev2 := EQ2.symm

@[rocq_alias eventval_list_match_determ_2]
theorem eventval_list_match_determ_2 (ge : Senv.t)
    (evl1 : List eventval) (tyl : List typ) (vl : List val)
    (MATCH1 : eventval_list_match ge evl1 tyl vl) (evl2 : List eventval)
    (MATCH2 : eventval_list_match ge evl2 tyl vl) : evl1 = evl2 := by
  induction MATCH1 generalizing evl2 with
  | evl_match_nil =>
      cases MATCH2
      rfl
  | evl_match_cons ev1 evl ty1 tyl v1 vl HEAD1 TAIL1 IH =>
      cases MATCH2 with
      | evl_match_cons ev2 evl2 _ _ _ _ HEAD2 TAIL2 =>
          have HHEAD : ev1 = ev2 :=
            eventval_match_determ_2 ge ev1 ev2 ty1 v1 HEAD1 HEAD2
          have HTAIL : evl = evl2 := IH evl2 TAIL2
          subst ev2
          subst evl2
          rfl

/-! ## Event-value validity and matching traces -/

@[rocq_alias eventval_valid]
def eventval_valid (ge : Senv.t) : eventval → Prop
  | EVint _ => True
  | EVlong _ => True
  | EVfloat _ => True
  | EVsingle _ => True
  | EVptr_global id _ => ge.public_symbol id = true

@[rocq_alias eventval_type]
def eventval_type : eventval → typ
  | EVint _ => typ.Tint
  | EVlong _ => typ.Tlong
  | EVfloat _ => typ.Tfloat
  | EVsingle _ => typ.Tsingle
  | EVptr_global _ _ => Tptr

@[rocq_alias eventval_match_receptive]
theorem eventval_match_receptive (ge : Senv.t)
    (ev1 : eventval) (ty : typ) (v1 : val) (ev2 : eventval)
    (MATCH : eventval_match ge ev1 ty v1)
    (_VALID1 : eventval_valid ge ev1) (VALID2 : eventval_valid ge ev2)
    (SAME_TYPE : eventval_type ev1 = eventval_type ev2) :
    ∃ v2, eventval_match ge ev2 ty v2 := by
  have MATCH_TYPE : eventval_type ev1 = ty := by
    cases MATCH <;> rfl
  have TYPE2 : eventval_type ev2 = ty := SAME_TYPE.symm.trans MATCH_TYPE
  have SELF_MATCH :
      ∃ v2, eventval_match ge ev2 (eventval_type ev2) v2 := by
    cases ev2 with
    | EVint i => exact ⟨Vint i, ev_match_int i⟩
    | EVlong i => exact ⟨Vlong i, ev_match_long i⟩
    | EVfloat f => exact ⟨Vfloat f, ev_match_float f⟩
    | EVsingle f => exact ⟨Vsingle f, ev_match_single f⟩
    | EVptr_global id ofs =>
        change ge.public_symbol id = true at VALID2
        rcases ge.public_symbol_exists id VALID2 with ⟨b, FIND⟩
        exact ⟨Vptr b ofs, ev_match_ptr id b ofs VALID2 FIND⟩
  rw [TYPE2] at SELF_MATCH
  exact SELF_MATCH

@[rocq_alias eventval_match_valid]
theorem eventval_match_valid (ge : Senv.t) (ev : eventval) (ty : typ)
    (v : val) (MATCH : eventval_match ge ev ty v) :
    eventval_valid ge ev := by
  cases MATCH with
  | ev_match_int i => exact True.intro
  | ev_match_long i => exact True.intro
  | ev_match_float f => exact True.intro
  | ev_match_single f => exact True.intro
  | ev_match_ptr id b ofs PUBLIC FIND => exact PUBLIC

@[rocq_alias eventval_match_same_type]
theorem eventval_match_same_type (ge : Senv.t)
    (ev1 : eventval) (ty : typ) (v1 : val) (ev2 : eventval) (v2 : val)
    (MATCH1 : eventval_match ge ev1 ty v1)
    (MATCH2 : eventval_match ge ev2 ty v2) :
    eventval_type ev1 = eventval_type ev2 := by
  have TYPE1 : eventval_type ev1 = ty := by
    cases MATCH1 <;> rfl
  have TYPE2 : eventval_type ev2 = ty := by
    cases MATCH2 <;> rfl
  exact TYPE1.trans TYPE2.symm

@[rocq_alias eventval_valid_preserved]
theorem eventval_valid_preserved
    (ge1 ge2 : Senv.t)
    (public_preserved : ∀ id,
      ge2.public_symbol id = ge1.public_symbol id)
    (ev : eventval) (VALID : eventval_valid ge1 ev) :
    eventval_valid ge2 ev := by
  cases ev with
  | EVint _ => exact True.intro
  | EVlong _ => exact True.intro
  | EVfloat _ => exact True.intro
  | EVsingle _ => exact True.intro
  | EVptr_global id ofs =>
      change ge1.public_symbol id = true at VALID
      change ge2.public_symbol id = true
      rw [public_preserved id]
      exact VALID

@[rocq_alias eventval_match_preserved]
theorem eventval_match_preserved (ge1 ge2 : Senv.t)
    (public_preserved : ∀ id,
      ge2.public_symbol id = ge1.public_symbol id)
    (symbols_preserved : ∀ id,
      ge2.find_symbol id = ge1.find_symbol id)
    (ev : eventval) (ty : typ) (v : val)
    (MATCH : eventval_match ge1 ev ty v) :
    eventval_match ge2 ev ty v := by
  cases MATCH with
  | ev_match_int i => exact ev_match_int i
  | ev_match_long i => exact ev_match_long i
  | ev_match_float f => exact ev_match_float f
  | ev_match_single f => exact ev_match_single f
  | ev_match_ptr id b ofs PUBLIC FIND =>
      apply ev_match_ptr id b ofs
      · rw [public_preserved id]
        exact PUBLIC
      · rw [symbols_preserved id]
        exact FIND

@[rocq_alias eventval_list_match_preserved]
theorem eventval_list_match_preserved (ge1 ge2 : Senv.t)
    (public_preserved : ∀ id,
      ge2.public_symbol id = ge1.public_symbol id)
    (symbols_preserved : ∀ id,
      ge2.find_symbol id = ge1.find_symbol id)
    (evl : List eventval) (tyl : List typ) (vl : List val)
    (MATCH : eventval_list_match ge1 evl tyl vl) :
    eventval_list_match ge2 evl tyl vl := by
  induction MATCH with
  | evl_match_nil => exact evl_match_nil
  | evl_match_cons ev1 evl ty1 tyl v1 vl HEAD TAIL IH =>
      exact evl_match_cons ev1 evl ty1 tyl v1 vl
        (eventval_match_preserved ge1 ge2 public_preserved
          symbols_preserved ev1 ty1 v1 HEAD)
        IH

@[rocq_alias match_traces]
inductive match_traces (ge : Senv.t) : trace → trace → Prop where
  | match_traces_E0 : match_traces ge E0 E0
  | match_traces_syscall (id : String) (args : List eventval)
      (res1 res2 : eventval)
      (VALID1 : eventval_valid ge res1)
      (VALID2 : eventval_valid ge res2)
      (TYPE : eventval_type res1 = eventval_type res2) :
      match_traces ge
        [Event_syscall id args res1] [Event_syscall id args res2]
  | match_traces_vload (chunk : memory_chunk) (id : ident)
      (ofs : ptrofs) (res1 res2 : eventval)
      (VALID1 : eventval_valid ge res1)
      (VALID2 : eventval_valid ge res2)
      (TYPE : eventval_type res1 = eventval_type res2) :
      match_traces ge
        [Event_vload chunk id ofs res1] [Event_vload chunk id ofs res2]
  | match_traces_vstore (chunk : memory_chunk) (id : ident)
      (ofs : ptrofs) (arg : eventval) :
      match_traces ge
        [Event_vstore chunk id ofs arg] [Event_vstore chunk id ofs arg]
  | match_traces_annot (id : String) (args : List eventval) :
      match_traces ge
        [Event_annot id args] [Event_annot id args]

export match_traces
  (match_traces_E0 match_traces_syscall match_traces_vload
    match_traces_vstore match_traces_annot)

@[rocq_alias match_traces_preserved]
theorem match_traces_preserved
    (ge1 ge2 : Senv.t)
    (public_preserved : ∀ id,
      ge2.public_symbol id = ge1.public_symbol id)
    (t1 t2 : trace) (MATCH : match_traces ge1 t1 t2) :
    match_traces ge2 t1 t2 := by
  cases MATCH with
  | match_traces_E0 => exact match_traces.match_traces_E0
  | match_traces_syscall id args res1 res2 VALID1 VALID2 TYPE =>
      exact match_traces.match_traces_syscall id args res1 res2
        (eventval_valid_preserved ge1 ge2 public_preserved res1 VALID1)
        (eventval_valid_preserved ge1 ge2 public_preserved res2 VALID2)
        TYPE
  | match_traces_vload chunk id ofs res1 res2 VALID1 VALID2 TYPE =>
      exact match_traces.match_traces_vload chunk id ofs res1 res2
        (eventval_valid_preserved ge1 ge2 public_preserved res1 VALID1)
        (eventval_valid_preserved ge1 ge2 public_preserved res2 VALID2)
        TYPE
  | match_traces_vstore chunk id ofs arg =>
      exact match_traces.match_traces_vstore chunk id ofs arg
  | match_traces_annot id args =>
      exact match_traces.match_traces_annot id args

@[rocq_alias output_event]
def output_event : event → Prop
  | Event_pterm => True
  | Event_syscall .. => False
  | Event_vload .. => False
  | Event_vstore .. => True
  | Event_annot .. => True

@[rocq_alias output_trace]
def output_trace : trace → Prop
  | [] => True
  | ev :: t => output_event ev ∧ output_trace t

/-! ## Binding pointer-valued events -/

@[rocq_alias symbols_inject]
def symbols_inject (f : meminj) (ge1 ge2 : Senv.t) : Prop :=
  (∀ id, ge2.public_symbol id = ge1.public_symbol id) ∧
  (∀ id b1 b2 delta,
    f b1 = some (b2, delta) → ge1.find_symbol id = some b1 →
      delta = 0 ∧ ge2.find_symbol id = some b2) ∧
  (∀ id b1,
    ge1.public_symbol id = true → ge1.find_symbol id = some b1 →
      ∃ b2, f b1 = some (b2, 0) ∧ ge2.find_symbol id = some b2) ∧
  (∀ b1 b2 delta,
    f b1 = some (b2, delta) →
      ge2.block_is_volatile b2 = ge1.block_is_volatile b1)

@[rocq_alias eventval_match_inject]
theorem eventval_match_inject (f : meminj) (ge1 ge2 : Senv.t)
    (symb_inj : symbols_inject f ge1 ge2)
    (ev : eventval) (ty : typ) (v1 v2 : val)
    (MATCH : eventval_match ge1 ev ty v1)
    (INJECT : Val.inject f v1 v2) :
    eventval_match ge2 ev ty v2 := by
  rcases symb_inj with ⟨A, B, C, D⟩
  cases MATCH with
  | ev_match_int i =>
      cases INJECT
      exact ev_match_int i
  | ev_match_long i =>
      cases INJECT
      exact ev_match_long i
  | ev_match_float x =>
      cases INJECT
      exact ev_match_float x
  | ev_match_single x =>
      cases INJECT
      exact ev_match_single x
  | ev_match_ptr id b1 ofs PUBLIC FIND =>
      cases INJECT with
      | inject_ptr _ _ b2 ofs2 delta INJ OFS =>
          rcases C id b1 PUBLIC FIND with ⟨b3, EQ, FS⟩
          have HPAIR : (b3, 0) = (b2, delta) :=
            Option.some.inj (EQ.symm.trans INJ)
          have HB : b3 = b2 := congrArg Prod.fst HPAIR
          have HDELTA : (0 : Int) = delta := congrArg Prod.snd HPAIR
          subst b2
          subst delta
          have HOFS : ofs2 = ofs := by
            rw [OFS]
            change Ptrofs.add ofs Ptrofs.zero = ofs
            exact Ptrofs.add_zero ofs
          rw [HOFS]
          exact ev_match_ptr id b3 ofs (by rw [A id]; exact PUBLIC) FS

@[rocq_alias eventval_match_inject_2]
theorem eventval_match_inject_2 (f : meminj) (ge1 ge2 : Senv.t)
    (symb_inj : symbols_inject f ge1 ge2)
    (ev : eventval) (ty : typ) (v1 : val)
    (MATCH : eventval_match ge1 ev ty v1) :
    ∃ v2, eventval_match ge2 ev ty v2 ∧ Val.inject f v1 v2 := by
  rcases symb_inj with ⟨A, B, C, D⟩
  cases MATCH with
  | ev_match_int i =>
      exact ⟨Vint i, ev_match_int i, Val.inject_int i⟩
  | ev_match_long i =>
      exact ⟨Vlong i, ev_match_long i, Val.inject_long i⟩
  | ev_match_float x =>
      exact ⟨Vfloat x, ev_match_float x, Val.inject_float x⟩
  | ev_match_single x =>
      exact ⟨Vsingle x, ev_match_single x, Val.inject_single x⟩
  | ev_match_ptr id b1 ofs PUBLIC FIND =>
      rcases C id b1 PUBLIC FIND with ⟨b2, INJ, FS⟩
      refine ⟨Vptr b2 ofs, ev_match_ptr id b2 ofs ?_ FS, ?_⟩
      · rw [A id]
        exact PUBLIC
      · apply Val.inject_ptr b1 ofs b2 ofs 0 INJ
        change ofs = Ptrofs.add ofs Ptrofs.zero
        exact (Ptrofs.add_zero ofs).symm

@[rocq_alias eventval_list_match_inject]
theorem eventval_list_match_inject (f : meminj) (ge1 ge2 : Senv.t)
    (symb_inj : symbols_inject f ge1 ge2)
    (evl : List eventval) (tyl : List typ) (vl1 : List val)
    (MATCH : eventval_list_match ge1 evl tyl vl1)
    (vl2 : List val) (INJECT : Val.inject_list f vl1 vl2) :
    eventval_list_match ge2 evl tyl vl2 := by
  induction MATCH generalizing vl2 with
  | evl_match_nil =>
      cases INJECT
      exact evl_match_nil
  | evl_match_cons ev1 evl ty1 tyl v1 vl HEAD TAIL IH =>
      cases INJECT with
      | inject_list_cons _ v2 _ vl2 V VL =>
          exact evl_match_cons ev1 evl ty1 tyl v2 vl2
            (eventval_match_inject f ge1 ge2 symb_inj
              ev1 ty1 v1 v2 HEAD V)
            (IH vl2 VL)

@[rocq_alias to_int_ev]
def to_int_ev (id : ident) (ofs : ptrofs)
    (gm : ident → Option Int) : Option val :=
  match gm id with
  | some addr =>
      some (if Archi.ptr64 then
        Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
      else
        Vint (Int.repr (addr + Ptrofs.unsigned ofs)))
  | none => none

@[rocq_alias eventval_bind]
def eventval_bind (gm : ident → Option Int) (e1 e2 : eventval) : Prop :=
  match e1, e2 with
  | EVptr_global id ofs, EVint i =>
      Archi.ptr64 = false ∧ to_int_ev id ofs gm = some (Vint i)
  | EVptr_global id ofs, EVlong i =>
      Archi.ptr64 = true ∧ to_int_ev id ofs gm = some (Vlong i)
  | _, _ => e1 = e2

@[rocq_alias eventval_bind_refl]
theorem eventval_bind_refl (gm : ident → Option Int) (ev : eventval) :
    eventval_bind gm ev ev := by
  cases ev <;> rfl

@[rocq_alias ge_binded]
def ge_binded (ge : Senv.t) (m : mem) (gm : ident → Option Int) : Prop :=
  ∀ id, ge.public_symbol id = true →
    ∀ b, ge.find_symbol id = some b →
      PTree.get b m.mem_concrete = gm id ∧
        ∃ addr, gm id = some addr

@[rocq_alias event_rel]
def event_rel (evval_rel : eventval → eventval → Prop)
    (e1 e2 : event) : Prop :=
  match e1, e2 with
  | Event_syscall st1 args1 res1, Event_syscall st2 args2 res2 =>
      st1 = st2 ∧ List.Forall₂ evval_rel args1 args2 ∧ evval_rel res1 res2
  | Event_vload chunk1 id1 ofs1 res1, Event_vload chunk2 id2 ofs2 res2 =>
      chunk1 = chunk2 ∧ id1 = id2 ∧ ofs1 = ofs2 ∧ evval_rel res1 res2
  | Event_vstore chunk1 id1 ofs1 arg1, Event_vstore chunk2 id2 ofs2 arg2 =>
      chunk1 = chunk2 ∧ id1 = id2 ∧ ofs1 = ofs2 ∧ evval_rel arg1 arg2
  | Event_annot id1 args1, Event_annot id2 args2 =>
      id1 = id2 ∧ List.Forall₂ evval_rel args1 args2
  | _, _ => e1 = e2

@[rocq_alias tr_rel]
def tr_rel (ev_rel : event → event → Prop) (tr1 tr2 : trace) : Prop :=
  List.Forall₂ ev_rel tr1 tr2

@[rocq_alias evval_rel]
def evval_rel (gvmap : ident → Option Int) : eventval → eventval → Prop :=
  eventval_bind gvmap

@[rocq_alias ev_rel]
def ev_rel (gvmap : ident → Option Int) : event → event → Prop :=
  event_rel (evval_rel gvmap)

@[rocq_alias eventval_list_eq]
theorem eventval_list_eq (ev1 ev2 : List eventval)
    (EQ : List.Forall₂ Eq ev1 ev2) : ev1 = ev2 := by
  induction EQ with
  | nil => rfl
  | cons H _ IH =>
      cases H
      rw [IH]

@[rocq_alias tr_rel_eq]
theorem tr_rel_eq (tr1 tr2 : trace)
    (EQ : tr_rel Eq tr1 tr2) : tr1 = tr2 := by
  induction EQ with
  | nil => rfl
  | cons H _ IH =>
      cases H
      rw [IH]

@[rocq_alias evval_rel_refl]
theorem evval_rel_refl (pm : ident → Option Int) (ev : eventval) :
    evval_rel pm ev ev := by
  exact eventval_bind_refl pm ev

@[rocq_alias evval_list_rel_refl]
theorem evval_list_rel_refl (pm : ident → Option Int)
    (ev : List eventval) : List.Forall₂ (evval_rel pm) ev ev := by
  induction ev with
  | nil => exact .nil
  | cons hd tl IH => exact .cons (evval_rel_refl pm hd) IH

@[rocq_alias ev_rel_refl]
theorem ev_rel_refl (pm : ident → Option Int) (ev : event) :
    ev_rel pm ev ev := by
  cases ev with
  | Event_pterm =>
      change Event_pterm = Event_pterm
      rfl
  | Event_syscall name args res =>
      change name = name ∧
        List.Forall₂ (evval_rel pm) args args ∧ evval_rel pm res res
      exact ⟨rfl, evval_list_rel_refl pm args, evval_rel_refl pm res⟩
  | Event_vload chunk id ofs res =>
      change chunk = chunk ∧ id = id ∧ ofs = ofs ∧ evval_rel pm res res
      exact ⟨rfl, rfl, rfl, evval_rel_refl pm res⟩
  | Event_vstore chunk id ofs arg =>
      change chunk = chunk ∧ id = id ∧ ofs = ofs ∧ evval_rel pm arg arg
      exact ⟨rfl, rfl, rfl, evval_rel_refl pm arg⟩
  | Event_annot text args =>
      change text = text ∧ List.Forall₂ (evval_rel pm) args args
      exact ⟨rfl, evval_list_rel_refl pm args⟩

@[rocq_alias tr_rel_refl]
theorem tr_rel_refl (ev_rel : event → event → Prop)
    (REFL : ∀ ev, ev_rel ev ev) (tr : trace) :
    tr_rel ev_rel tr tr := by
  induction tr with
  | nil => exact .nil
  | cons hd tl IH => exact .cons (REFL hd) IH

@[rocq_alias tr_rel_app]
theorem tr_rel_app (ev_rel : event → event → Prop)
    (tr1 tr1' tr2 tr2' : trace)
    (TR1 : tr_rel ev_rel tr1 tr1')
    (TR2 : tr_rel ev_rel tr2 tr2') :
    tr_rel ev_rel (tr1 ** tr2) (tr1' ** tr2') := by
  exact List.rel_append TR1 TR2

@[rocq_alias eventval_match_binded]
theorem eventval_match_binded (ge : Senv.t) (ev1 : eventval)
    (ty : typ) (m : mem) (v1 v2 : val) (gm : ident → Option Int)
    (GB : ge_binded ge m gm)
    (EM : eventval_match ge ev1 ty v1)
    (BIND : val_intptr m v1 v2) :
    ∃ ev2, eventval_match ge ev2 ty v2 ∧ evval_rel gm ev1 ev2 := by
  cases EM with
  | ev_match_int i =>
      cases BIND
      exact ⟨EVint i, ev_match_int i, evval_rel_refl gm (EVint i)⟩
  | ev_match_long i =>
      cases BIND
      exact ⟨EVlong i, ev_match_long i, evval_rel_refl gm (EVlong i)⟩
  | ev_match_float x =>
      cases BIND
      exact ⟨EVfloat x, ev_match_float x, evval_rel_refl gm (EVfloat x)⟩
  | ev_match_single x =>
      cases BIND
      exact ⟨EVsingle x, ev_match_single x, evval_rel_refl gm (EVsingle x)⟩
  | ev_match_ptr id b ofs PUBLIC FIND =>
      cases BIND with
      | val_intptr_ptr_ptr =>
          exact ⟨EVptr_global id ofs,
            ev_match_ptr id b ofs PUBLIC FIND,
            evval_rel_refl gm (EVptr_global id ofs)⟩
      | val_intptr_ptr_int i _ _ BIT TOINT =>
          rcases GB id PUBLIC b FIND with ⟨CONCRETE, addr, GM⟩
          refine ⟨EVint i, ?_, ?_⟩
          · have TPTR : Tptr = typ.Tint := by
              unfold Tptr
              rw [BIT]
              simp only [Bool.false_eq_true, if_false]
            rw [TPTR]
            exact ev_match_int i
          · change Archi.ptr64 = false ∧
              to_int_ev id ofs gm = some (Vint i)
            refine ⟨BIT, ?_⟩
            have PTR : Mem.ptr2int b (Ptrofs.unsigned ofs) m =
                some (addr + Ptrofs.unsigned ofs) := by
              unfold Mem.ptr2int
              rw [CONCRETE, GM]
              rfl
            change (match Mem.ptr2int b (Ptrofs.unsigned ofs) m with
              | some z => some (if Archi.ptr64 then
                  Vlong (Int64.repr z) else Vint (Int.repr z))
              | none => none) = some (Vint i) at TOINT
            rw [PTR, BIT] at TOINT
            unfold to_int_ev
            rw [GM, BIT]
            exact TOINT
      | val_intptr_ptr_long i _ _ BIT TOINT =>
          rcases GB id PUBLIC b FIND with ⟨CONCRETE, addr, GM⟩
          refine ⟨EVlong i, ?_, ?_⟩
          · have TPTR : Tptr = typ.Tlong := by
              unfold Tptr
              rw [BIT]
              rw [if_pos rfl]
            rw [TPTR]
            exact ev_match_long i
          · change Archi.ptr64 = true ∧
              to_int_ev id ofs gm = some (Vlong i)
            refine ⟨BIT, ?_⟩
            have PTR : Mem.ptr2int b (Ptrofs.unsigned ofs) m =
                some (addr + Ptrofs.unsigned ofs) := by
              unfold Mem.ptr2int
              rw [CONCRETE, GM]
              rfl
            change (match Mem.ptr2int b (Ptrofs.unsigned ofs) m with
              | some z => some (if Archi.ptr64 then
                  Vlong (Int64.repr z) else Vint (Int.repr z))
              | none => none) = some (Vlong i) at TOINT
            rw [PTR, BIT] at TOINT
            unfold to_int_ev
            rw [GM, BIT]
            exact TOINT

@[rocq_alias eventval_list_match_binded]
theorem eventval_list_match_binded (ge : Senv.t)
    (evl1 : List eventval) (tyl : List typ) (m : mem)
    (vl1 vl2 : List val) (gm : ident → Option Int)
    (GB : ge_binded ge m gm)
    (EM : eventval_list_match ge evl1 tyl vl1)
    (BIND : val_intptrist m vl1 vl2) :
    ∃ evl2, eventval_list_match ge evl2 tyl vl2 ∧
      List.Forall₂ (evval_rel gm) evl1 evl2 := by
  induction EM generalizing vl2 with
  | evl_match_nil =>
      cases BIND
      exact ⟨[], evl_match_nil, .nil⟩
  | evl_match_cons ev1 evl ty1 tyl v1 vl HEAD TAIL IH =>
      cases BIND with
      | val_intptr_cons _ v2 _ vl2 HEAD_BIND TAIL_BIND =>
          rcases IH vl2 TAIL_BIND with ⟨evl2, TAIL_MATCH, TAIL_REL⟩
          rcases eventval_match_binded ge ev1 ty1 m v1 v2 gm
              GB HEAD HEAD_BIND with ⟨ev2, HEAD_MATCH, HEAD_REL⟩
          exact ⟨ev2 :: evl2,
            evl_match_cons ev2 evl2 ty1 tyl v2 vl2 HEAD_MATCH TAIL_MATCH,
            .cons HEAD_REL TAIL_REL⟩

/-! ## Semantics of volatile memory accesses -/

@[rocq_alias volatile_load]
inductive volatile_load (ge : Senv.t) :
    memory_chunk → mem → block → ptrofs → trace → val → Prop where
  | volatile_load_vol
      (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs)
      (id : ident) (ev : eventval) (v : val)
      (VLPERM : Mem.perm m b (Ptrofs.unsigned ofs) Cur Nonempty)
      (VOLATILE : ge.block_is_volatile b = true)
      (SYMBOL : ge.find_symbol id = some b)
      (MATCH : eventval_match ge ev (type_of_chunk chunk) v) :
      volatile_load ge chunk m b ofs
        [Event_vload chunk id ofs ev] (Val.load_result chunk v)
  | volatile_load_nonvol
      (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs)
      (v : val)
      (NONVOLATILE : ge.block_is_volatile b = false)
      (LOAD : Mem.load chunk m b (Ptrofs.unsigned ofs) = some v) :
      volatile_load ge chunk m b ofs E0 v

export volatile_load (volatile_load_vol volatile_load_nonvol)

@[rocq_alias volatile_store]
inductive volatile_store (ge : Senv.t) :
    memory_chunk → mem → block → ptrofs → val → trace → mem → Prop where
  | volatile_store_vol
      (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs)
      (id : ident) (ev : eventval) (v : val)
      (VLPERM : Mem.perm m b (Ptrofs.unsigned ofs) Cur Nonempty)
      (VOLATILE : ge.block_is_volatile b = true)
      (SYMBOL : ge.find_symbol id = some b)
      (MATCH : eventval_match ge ev (type_of_chunk chunk)
        (Val.load_result chunk v)) :
      volatile_store ge chunk m b ofs v
        [Event_vstore chunk id ofs ev] m
  | volatile_store_nonvol
      (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs)
      (v : val) (m' : mem)
      (NONVOLATILE : ge.block_is_volatile b = false)
      (STORE : Mem.store chunk m b (Ptrofs.unsigned ofs) v = some m') :
      volatile_store ge chunk m b ofs v E0 m'

export volatile_store (volatile_store_vol volatile_store_nonvol)

/-! ## Semantics of external functions -/

@[rocq_alias extcall_sem]
def extcall_sem : Type :=
  Senv.t → List val → mem → trace → val → mem → Prop

@[rocq_alias loc_out_of_bounds]
def loc_out_of_bounds (m : mem) (b : block) (ofs : _root_.Int) : Prop :=
  ¬Mem.perm m b ofs Max Nonempty

@[rocq_alias loc_not_writable]
def loc_not_writable (m : mem) (b : block) (ofs : _root_.Int) : Prop :=
  ¬Mem.perm m b ofs Max Writable

@[rocq_alias loc_unmapped]
def loc_unmapped (f : meminj) (b : block) (_ofs : _root_.Int) : Prop :=
  f b = none

@[rocq_alias loc_out_of_reach]
def loc_out_of_reach (f : meminj) (m : mem) (b : block)
    (ofs : _root_.Int) : Prop :=
  ∀ b0 delta, f b0 = some (b, delta) →
    ¬Mem.perm m b0 (ofs - delta) Max Nonempty

@[rocq_alias inject_separated]
def inject_separated (f f' : meminj) (m1 m2 : mem) : Prop :=
  ∀ b1 b2 delta,
    f b1 = none → f' b1 = some (b2, delta) →
      ¬Mem.valid_block m1 b1 ∧ ¬Mem.valid_block m2 b2

@[rocq_alias nonempty_perm]
def nonempty_perm (m : mem) (b : block) (ofs : _root_.Int) : Prop :=
  Mem.perm m b ofs Max Nonempty ∧
    ∀ k p, Mem.perm m b ofs k p → p = Nonempty

@[rocq_alias self_inj]
def self_inj (f : meminj) : Prop :=
  ∀ b b' delta, f b = some (b', delta) → b = b' ∧ delta = 0

@[rocq_alias extcall_properties_common]
structure extcall_properties_common (sem : extcall_sem)
    (sg : signature) : Prop where
  ec_well_typed : ∀ ge vargs m1 t vres m2,
    sem ge vargs m1 t vres m2 → Val.has_rettype vres sg.sig_res
  ec_symbols_preserved : ∀ ge1 ge2 vargs m1 t vres m2,
    Senv.equiv ge1 ge2 →
    sem ge1 vargs m1 t vres m2 →
    sem ge2 vargs m1 t vres m2
  ec_valid_block : ∀ ge vargs m1 t vres m2 b,
    sem ge vargs m1 t vres m2 →
    Mem.valid_block m1 b → Mem.valid_block m2 b
  ec_max_perm : ∀ ge vargs m1 t vres m2 b ofs p,
    sem ge vargs m1 t vres m2 →
    Mem.valid_block m1 b →
    Mem.perm m2 b ofs Max p → Mem.perm m1 b ofs Max p
  ec_readonly : ∀ ge vargs m1 t vres m2 b ofs n bytes,
    sem ge vargs m1 t vres m2 →
    Mem.valid_block m1 b →
    Mem.loadbytes m2 b ofs n = some bytes →
    (∀ i, ofs ≤ i ∧ i < ofs + n →
      ¬Mem.perm m1 b i Max Writable) →
    Mem.loadbytes m1 b ofs n = some bytes
  ec_binds : ∀ ge vargs m1 t vres m2,
    sem ge vargs m1 t vres m2 →
    ∀ b caddr, PTree.get b m1.mem_concrete = some caddr →
      PTree.get b m2.mem_concrete = some caddr
  ec_nonempty : ∀ ge vargs m1 t vres m2,
    sem ge vargs m1 t vres m2 →
    ∀ b ofs, nonempty_perm m1 b ofs → nonempty_perm m2 b ofs

@[rocq_alias extcall_properties_backward]
structure extcall_properties_backward (sem : extcall_sem)
    (sg : signature) : Prop where
  ec_properties_backward_common : extcall_properties_common sem sg
  ec_mem_extends_backward : ∀ ge vargs m1 t vres' m2' m1' vargs',
    sem ge vargs' m1' t vres' m2' →
    Mem.«extends» m1 m1' →
    Val.lessdef_list vargs vargs' →
    (∃ vres m2,
      sem ge vargs m1 t vres m2 ∧
      Val.lessdef vres vres' ∧
      Mem.«extends» m2 m2' ∧
      Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
    (∀ t' vres m2, ¬sem ge vargs m1 t' vres m2) ∨
    (¬trace_intact t ∧
      ∃ t' vres1 m21,
        sem ge vargs m1 t' vres1 m21 ∧
        ∃ tl, t' = trace_cut_pterm t ++ tl)
  ec_mem_extends_backward_progress :
    ∀ ge vargs m1 t vres m2 m1' vargs',
      sem ge vargs m1 t vres m2 →
      Mem.«extends» m1 m1' →
      Val.lessdef_list vargs vargs' →
      ∃ t' vres' m2', sem ge vargs' m1' t' vres' m2'
  ec_mem_inject_backward :
    ∀ ge1 ge2 vargs m1 t vres' m2' f m1' vargs',
      symbols_inject f ge1 ge2 →
      sem ge2 vargs' m1' t vres' m2' →
      Mem.inject f m1 m1' →
      Val.inject_list f vargs vargs' →
      (∃ f' vres m2,
        sem ge1 vargs m1 t vres m2 ∧
        Val.inject f' vres vres' ∧
        Mem.inject f' m2 m2' ∧
        Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
        Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
        inject_incr f f' ∧
        inject_separated f f' m1 m1') ∨
      (∀ t' vres m2, ¬sem ge1 vargs m1 t' vres m2) ∨
      (¬trace_intact t ∧
        ∃ t' vres1 m21,
          sem ge1 vargs m1 t' vres1 m21 ∧
          ∃ tl, t' = trace_cut_pterm t ++ tl)
  ec_mem_inject_backward_progress :
    ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
      symbols_inject f ge1 ge2 →
      sem ge1 vargs m1 t vres m2 →
      Mem.inject f m1 m1' →
      Val.inject_list f vargs vargs' →
      ∃ t'' vres' m2', sem ge2 vargs' m1' t'' vres' m2'
  ec_sound : ∀ ge vargs m1 m2 t vres f,
    self_inj f →
    symbols_inject f ge ge →
    sem ge vargs m1 t vres m2 →
    Mem.inject f m1 m1 →
    Val.inject_list f vargs vargs →
    ∃ f',
      Val.inject f' vres vres ∧
      Mem.inject f' m2 m2 ∧
      Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
      Mem.unchanged_on (loc_out_of_reach f m1) m1 m2 ∧
      inject_incr f f' ∧
      inject_separated f f' m1 m1
  ec_concrete_extends_backward :
    ∀ ge vargs m1 t' vres' m2' m1' vargs' gm,
      ge_binded ge m1' gm →
      sem ge vargs' m1' t' vres' m2' →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      (∃ t vres m2,
        tr_rel (ev_rel gm) t t' ∧
        sem ge vargs m1 t vres m2 ∧
        val_intptr m2' vres vres' ∧
        concrete_extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
      (∀ t vres m2, ¬sem ge vargs m1 t vres m2) ∨
      (¬trace_intact t' ∧
        ∃ t vres1 m21,
          sem ge vargs m1 t vres1 m21 ∧
          ∃ tl, tr_rel (ev_rel gm) t (trace_cut_pterm t' ++ tl))
  ec_concrete_extends_backward_progress :
    ∀ ge vargs m1 t vres m2 m1' vargs' gm,
      ge_binded ge m1' gm →
      sem ge vargs m1 t vres m2 →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      ∃ t'' vres' m2', sem ge vargs' m1' t'' vres' m2'

@[rocq_alias extcall_properties]
structure extcall_properties (sem : extcall_sem) (sg : signature) : Prop where
  ec_properties_common : extcall_properties_common sem sg
  ec_trace_length : ∀ ge vargs m t vres m',
    sem ge vargs m t vres m' → t.length ≤ 1
  ec_mem_extends : ∀ ge vargs m1 t vres m2 m1' vargs',
    sem ge vargs m1 t vres m2 →
    Mem.«extends» m1 m1' →
    Val.lessdef_list vargs vargs' →
    ∃ vres' m2',
      sem ge vargs' m1' t vres' m2' ∧
      Val.lessdef vres vres' ∧
      Mem.«extends» m2 m2' ∧
      Mem.unchanged_on (loc_out_of_bounds m1) m1' m2'
  ec_mem_inject : ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
    symbols_inject f ge1 ge2 →
    sem ge1 vargs m1 t vres m2 →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    ∃ f' vres' m2',
      sem ge2 vargs' m1' t vres' m2' ∧
      Val.inject f' vres vres' ∧
      Mem.inject f' m2 m2' ∧
      Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
      Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
      inject_incr f f' ∧
      inject_separated f f' m1 m1'
  ec_mem_concrete_extends :
    ∀ ge vargs m1 t vres m2 m1' vargs' gm,
      ge_binded ge m1' gm →
      sem ge vargs m1 t vres m2 →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      ∃ t' vres' m2',
        tr_rel (ev_rel gm) t t' ∧
        sem ge vargs' m1' t' vres' m2' ∧
        val_intptr m2' vres vres' ∧
        concrete_extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2'
  ec_receptive : ∀ ge vargs m t1 vres1 m1 t2,
    sem ge vargs m t1 vres1 m1 →
    match_traces ge t1 t2 →
    ∃ vres2 m2, sem ge vargs m t2 vres2 m2
  ec_determ : ∀ ge vargs m t1 vres1 m1 t2 vres2 m2,
    sem ge vargs m t1 vres1 m1 →
    sem ge vargs m t2 vres2 m2 →
    t1 = t2 ∧ vres1 = vres2 ∧ m1 = m2
  ec_binds_rev : ∀ ge vargs m1 t vres m2,
    sem ge vargs m1 t vres m2 →
    ∀ b caddr, PTree.get b m2.mem_concrete = some caddr →
      PTree.get b m1.mem_concrete = some caddr

@[rocq_alias volatile_load_sem]
inductive volatile_load_sem (chunk : memory_chunk) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | volatile_load_sem_intro
      (b : block) (ofs : ptrofs) (m : mem) (t : trace) (v addr : val)
      (TOPTR : Mem.to_ptr addr m = some (Vptr b ofs))
      (LOAD : volatile_load ge chunk m b ofs t v) :
      volatile_load_sem chunk ge [addr] m t v m

export volatile_load_sem (volatile_load_sem_intro)

@[rocq_alias volatile_load_preserved]
theorem volatile_load_preserved (ge1 ge2 : Senv.t) (chunk : memory_chunk)
    (m : mem) (b : block) (ofs : ptrofs) (t : trace) (v : val)
    (EQUIV : Senv.equiv ge1 ge2)
    (LOAD : volatile_load ge1 chunk m b ofs t v) :
    volatile_load ge2 chunk m b ofs t v := by
  rcases EQUIV with ⟨SYMBOLS, PUBLIC, VOLATILE⟩
  cases LOAD with
  | volatile_load_vol =>
      rename_i id ev v VLPERM VOL SYMBOL MATCH
      apply volatile_load_vol chunk m b ofs id ev v VLPERM
      · rw [VOLATILE b]
        exact VOL
      · rw [SYMBOLS id]
        exact SYMBOL
      · exact eventval_match_preserved ge1 ge2 PUBLIC SYMBOLS
          ev (type_of_chunk chunk) v MATCH
  | volatile_load_nonvol =>
      rename_i NONVOL LOAD
      apply volatile_load_nonvol chunk m b ofs v
      · rw [VOLATILE b]
        exact NONVOL
      · exact LOAD

@[rocq_alias volatile_load_concrete_extends]
theorem volatile_load_concrete_extends
    (ge : Senv.t) (chunk : memory_chunk) (m : mem)
    (b : block) (ofs : ptrofs) (t : trace) (v : val) (m' : mem)
    (LOAD : volatile_load ge chunk m b ofs t v)
    (CONC : concrete_extends m m') :
    ∃ v', volatile_load ge chunk m' b ofs t v' ∧
      val_intptr m' v v' := by
  cases LOAD with
  | volatile_load_vol id ev v VLPERM VOLATILE SYMBOL MATCH =>
      refine ⟨Val.load_result chunk v, ?_, val_intptr_refl m' _⟩
      exact volatile_load_vol chunk m' b ofs id ev v
        (concrete_extends_perm_implies m m' CONC b
          (Ptrofs.unsigned ofs) Cur Nonempty VLPERM)
        VOLATILE SYMBOL MATCH
  | volatile_load_nonvol v NONVOLATILE LOAD =>
      obtain ⟨v', LOAD', BIND⟩ := load_concrete_extends
        chunk m m' b (Ptrofs.unsigned ofs) v CONC LOAD
      exact ⟨v', volatile_load_nonvol chunk m' b ofs v'
        NONVOLATILE LOAD', BIND⟩

@[rocq_alias volatile_load_extends]
theorem volatile_load_extends (ge : Senv.t) (chunk : memory_chunk)
    (m : mem) (b : block) (ofs : ptrofs) (t : trace) (v : val)
    (m' : mem) (LOAD : volatile_load ge chunk m b ofs t v)
    (MEXT : Mem.extends m m') :
    ∃ v', volatile_load ge chunk m' b ofs t v' ∧ Val.lessdef v v' := by
  cases LOAD with
  | volatile_load_vol id ev value VLPERM VOLATILE SYMBOL MATCH =>
      refine ⟨Val.load_result chunk value, ?_, Val.lessdef_refl _⟩
      exact volatile_load_vol chunk m' b ofs id ev value
        (Mem.perm_extends m m' b (Ptrofs.unsigned ofs) Cur Nonempty
          MEXT VLPERM)
        VOLATILE SYMBOL MATCH
  | volatile_load_nonvol value NONVOLATILE SOURCE_LOAD =>
      rcases Mem.load_extends chunk m m' b (Ptrofs.unsigned ofs)
          v MEXT SOURCE_LOAD with
        ⟨value', TARGET_LOAD, LESS⟩
      exact ⟨value',
        volatile_load_nonvol chunk m' b ofs value'
          NONVOLATILE TARGET_LOAD,
        LESS⟩

private theorem volatile_load_sem_mem_extends_backward_progress
    (chunk : memory_chunk) (ge : Senv.t) (vargs : List val)
    (m1 : mem) (t : trace) (vres : val) (m2 m1' : mem)
    (vargs' : List val)
    (CALLSRC : volatile_load_sem chunk ge vargs m1 t vres m2)
    (MEXT : Mem.extends m1 m1')
    (ARGS : Val.lessdef_list vargs vargs') :
    ∃ t' vres' m2', volatile_load_sem chunk ge vargs' m1' t' vres' m2' := by
  cases CALLSRC with
  | volatile_load_sem_intro b ofs _ _ _ addr TOPTR LOAD =>
      cases ARGS with
      | lessdef_list_cons _ addr' _ tail ADDR_LESS TAIL_LESS =>
          cases TAIL_LESS
          have TARGET_TOPTR := Mem.to_ptr_extends m1 addr addr' m1'
            (Vptr b ofs) MEXT ADDR_LESS TOPTR
          rcases volatile_load_extends ge chunk m1 b ofs t vres m1'
              LOAD MEXT with
            ⟨vres', TARGET_LOAD, LESS⟩
          exact ⟨t, vres', m1',
            volatile_load_sem_intro b ofs m1' t vres' addr'
              TARGET_TOPTR TARGET_LOAD⟩

@[rocq_alias volatile_load_inject]
theorem volatile_load_inject (ge1 ge2 : Senv.t) (f : meminj)
    (chunk : memory_chunk) (m : mem) (b : block) (ofs : ptrofs)
    (t : trace) (v : val) (b' : block) (ofs' : ptrofs) (m' : mem)
    (SYMBOLS : symbols_inject f ge1 ge2)
    (LOAD : volatile_load ge1 chunk m b ofs t v)
    (ADDR_INJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs'))
    (MEM_INJECT : Mem.inject f m m') :
    ∃ v', volatile_load ge2 chunk m' b' ofs' t v' ∧
      Val.inject f v v' := by
  cases LOAD with
  | volatile_load_vol id ev value VLPERM VOLATILE SYMBOL MATCH =>
      cases ADDR_INJECT with
      | inject_ptr _ _ _ _ delta MAP OFFSET =>
          rcases SYMBOLS.2.1 id b b' delta MAP SYMBOL with
            ⟨DELTA_ZERO, TARGET_SYMBOL⟩
          subst delta
          have OFFSET_EQ : ofs' = ofs := by
            rw [OFFSET]
            change Ptrofs.add ofs Ptrofs.zero = ofs
            exact Ptrofs.add_zero ofs
          have TARGET_PERM :
              Mem.perm m' b' (Ptrofs.unsigned ofs) Cur Nonempty := by
            have INJECTED := Mem.perm_inject f m m' b b' 0
              (Ptrofs.unsigned ofs) Cur Nonempty MAP MEM_INJECT VLPERM
            simpa only [_root_.Int.add_zero] using INJECTED
          have TARGET_VOLATILE : ge2.block_is_volatile b' = true := by
            rw [SYMBOLS.2.2.2 b b' 0 MAP]
            exact VOLATILE
          rcases eventval_match_inject_2 f ge1 ge2 SYMBOLS ev
              (type_of_chunk chunk) value MATCH with
            ⟨value', TARGET_MATCH, VALUE_INJECT⟩
          refine ⟨Val.load_result chunk value', ?_,
            Val.load_result_inject f chunk value value' VALUE_INJECT⟩
          rw [OFFSET_EQ]
          exact volatile_load_vol chunk m' b' ofs id ev value'
            TARGET_PERM TARGET_VOLATILE TARGET_SYMBOL TARGET_MATCH
  | volatile_load_nonvol _ NONVOLATILE SOURCE_LOAD =>
      cases ADDR_INJECT with
      | inject_ptr _ _ _ _ delta MAP OFFSET =>
          have SOURCE_VALID := Mem.load_valid_access m chunk b
            (Ptrofs.unsigned ofs) v SOURCE_LOAD
          have SOURCE_NONEMPTY :
              Mem.perm m b (Ptrofs.unsigned ofs) Cur Nonempty :=
            Mem.perm_implies m b (Ptrofs.unsigned ofs) Cur Readable
              Nonempty (SOURCE_VALID.1 (Ptrofs.unsigned ofs) (le_refl _)
                (by have POS := size_chunk_pos chunk; omega))
              (perm_any_N Readable)
          have TARGET_OFFSET :
              Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs + delta := by
            rw [OFFSET]
            exact Mem.address_inject f m m' b ofs b' delta Nonempty
              MEM_INJECT SOURCE_NONEMPTY MAP
          rcases Mem.load_inject f m m' chunk b (Ptrofs.unsigned ofs)
              b' delta v MEM_INJECT SOURCE_LOAD MAP with
            ⟨value', TARGET_LOAD, VALUE_INJECT⟩
          have TARGET_NONVOLATILE : ge2.block_is_volatile b' = false := by
            rw [SYMBOLS.2.2.2 b b' delta MAP]
            exact NONVOLATILE
          refine ⟨value', ?_, VALUE_INJECT⟩
          apply volatile_load_nonvol chunk m' b' ofs' value'
          · exact TARGET_NONVOLATILE
          · rw [TARGET_OFFSET]
            exact TARGET_LOAD

private theorem eventval_match_inject_backward_aux
    (f : meminj) (ge1 ge2 : Senv.t)
    (SYMBOLS : symbols_inject f ge1 ge2)
    (ev : eventval) (ty : typ) (v2 : val)
    (MATCH : eventval_match ge2 ev ty v2) :
    ∃ v1, eventval_match ge1 ev ty v1 ∧ Val.inject f v1 v2 := by
  cases MATCH with
  | ev_match_int i =>
      exact ⟨Vint i, ev_match_int i, Val.inject_int i⟩
  | ev_match_long i =>
      exact ⟨Vlong i, ev_match_long i, Val.inject_long i⟩
  | ev_match_float x =>
      exact ⟨Vfloat x, ev_match_float x, Val.inject_float x⟩
  | ev_match_single x =>
      exact ⟨Vsingle x, ev_match_single x, Val.inject_single x⟩
  | ev_match_ptr id b2 ofs PUBLIC FIND =>
      have SOURCE_PUBLIC : ge1.public_symbol id = true := by
        rw [← SYMBOLS.1 id]
        exact PUBLIC
      rcases ge1.public_symbol_exists id SOURCE_PUBLIC with
        ⟨b1, SOURCE_FIND⟩
      rcases SYMBOLS.2.2.1 id b1 SOURCE_PUBLIC SOURCE_FIND with
        ⟨mapped, MAP, TARGET_FIND⟩
      have BLOCK_EQ : mapped = b2 :=
        Option.some.inj (TARGET_FIND.symm.trans FIND)
      subst mapped
      refine ⟨Vptr b1 ofs,
        ev_match_ptr id b1 ofs SOURCE_PUBLIC SOURCE_FIND, ?_⟩
      apply Val.inject_ptr b1 ofs b2 ofs 0 MAP
      change ofs = Ptrofs.add ofs Ptrofs.zero
      exact (Ptrofs.add_zero ofs).symm

@[rocq_alias volatile_load_perm]
theorem volatile_load_perm (ge : Senv.t) (chunk : memory_chunk)
    (m : mem) (b : block) (ofs : ptrofs) (t : trace) (v : val)
    (LOAD : volatile_load ge chunk m b ofs t v) :
    Mem.perm m b (Ptrofs.unsigned ofs) Cur Nonempty := by
  cases LOAD with
  | volatile_load_vol id ev v VLPERM VOLATILE SYMBOL MATCH =>
      exact VLPERM
  | volatile_load_nonvol v NONVOLATILE LOAD =>
      have ACCESS := Mem.load_valid_access m chunk b
        (Ptrofs.unsigned ofs) v LOAD
      have READABLE := ACCESS.1 (Ptrofs.unsigned ofs) (by omega)
        (by have := size_chunk_pos chunk; omega)
      exact Mem.perm_implies m b (Ptrofs.unsigned ofs) Cur
        Readable Nonempty READABLE (perm_any_N Readable)

@[rocq_alias volatile_load_extends_backward]
theorem volatile_load_extends_backward
    (ge : Senv.t) (chunk : memory_chunk) (m : mem)
    (b : block) (ofs : ptrofs) (t : trace) (v' : val) (m' : mem)
    (VLOADTGT : volatile_load ge chunk m' b ofs t v')
    (MEXT : Mem.extends m m') :
    (∃ v, volatile_load ge chunk m b ofs t v ∧ Val.lessdef v v') ∨
      (∀ t v, ¬volatile_load ge chunk m b ofs t v) := by
  cases VLOADTGT with
  | volatile_load_vol id ev value TARGET_PERM VOLATILE SYMBOL MATCH =>
      classical
      by_cases SOURCE_PERM :
          Mem.perm m b (Ptrofs.unsigned ofs) Cur Nonempty
      · apply Or.inl
        exact ⟨Val.load_result chunk value,
          volatile_load_vol chunk m b ofs id ev value SOURCE_PERM
            VOLATILE SYMBOL MATCH,
          Val.lessdef_refl _⟩
      · apply Or.inr
        intro sourceTrace sourceValue SOURCE_LOAD
        exact SOURCE_PERM
          (volatile_load_perm ge chunk m b ofs sourceTrace sourceValue
            SOURCE_LOAD)
  | volatile_load_nonvol v' NONVOLATILE TARGET_LOAD =>
      rcases Mem.load_extends_backward chunk m m' b
          (Ptrofs.unsigned ofs) v' MEXT TARGET_LOAD with
        SOURCE | SOURCE_FAIL
      · rcases SOURCE with ⟨sourceValue, SOURCE_LOAD, LESS⟩
        exact Or.inl ⟨sourceValue,
          volatile_load_nonvol chunk m b ofs sourceValue
            NONVOLATILE SOURCE_LOAD,
          LESS⟩
      · apply Or.inr
        intro sourceTrace sourceValue SOURCE_LOAD
        cases SOURCE_LOAD with
        | volatile_load_vol id ev value SOURCE_PERM SOURCE_VOLATILE
            SOURCE_SYMBOL SOURCE_MATCH =>
            rw [NONVOLATILE] at SOURCE_VOLATILE
            contradiction
        | volatile_load_nonvol value SOURCE_NONVOLATILE SOURCE_MEMORY_LOAD =>
            rw [SOURCE_FAIL] at SOURCE_MEMORY_LOAD
            contradiction

private theorem volatile_load_sem_mem_extends_backward
    (chunk : memory_chunk) :
    ∀ ge vargs m1 t vres' m2' m1' vargs',
      volatile_load_sem chunk ge vargs' m1' t vres' m2' →
      Mem.extends m1 m1' →
      Val.lessdef_list vargs vargs' →
      (∃ vres m2,
        volatile_load_sem chunk ge vargs m1 t vres m2 ∧
        Val.lessdef vres vres' ∧
        Mem.extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
      (∀ t' vres m2,
        ¬volatile_load_sem chunk ge vargs m1 t' vres m2) ∨
      (¬trace_intact t ∧
        ∃ t' vres1 m21,
          volatile_load_sem chunk ge vargs m1 t' vres1 m21 ∧
          ∃ tl, t' = trace_cut_pterm t ++ tl) := by
  intro ge vargs m1 t vres' m2' m1' vargs' CALLTGT MEXT ARGS
  classical
  by_cases EXISTS : ∃ sourceTrace sourceResult sourceMem,
      volatile_load_sem chunk ge vargs m1
        sourceTrace sourceResult sourceMem
  · rcases EXISTS with
      ⟨sourceTrace, sourceResult, sourceMem, CALLSRC⟩
    cases CALLSRC with
    | volatile_load_sem_intro sourceBlock sourceOfs _ _ sourceValue
        sourceAddr SOURCE_TOPTR SOURCE_LOAD =>
        cases ARGS with
        | lessdef_list_cons _ targetAddr _ targetTail ADDR_LESS TAIL_LESS =>
            cases TAIL_LESS
            have TARGET_TOPTR := Mem.to_ptr_extends m1 sourceAddr
              targetAddr m1' (Vptr sourceBlock sourceOfs)
              MEXT ADDR_LESS SOURCE_TOPTR
            cases CALLTGT with
            | volatile_load_sem_intro targetBlock targetOfs _ _ targetValue
                _ TARGET_TOPTR' TARGET_LOAD =>
                have POINTER : (Vptr sourceBlock sourceOfs) =
                    Vptr targetBlock targetOfs := Option.some.inj
                  (TARGET_TOPTR.symm.trans TARGET_TOPTR')
                cases POINTER
                rcases volatile_load_extends_backward ge chunk m1
                    sourceBlock sourceOfs t vres' m2'
                    TARGET_LOAD MEXT with
                  SOURCE | SOURCE_FAIL
                · rcases SOURCE with ⟨value, LOAD, LESS⟩
                  apply Or.inl
                  exact ⟨value, m1,
                    volatile_load_sem_intro sourceBlock sourceOfs m1 t
                      value sourceAddr SOURCE_TOPTR LOAD,
                    LESS, MEXT, Mem.unchanged_on_refl _ _⟩
                · exact False.elim
                    (SOURCE_FAIL sourceTrace sourceResult SOURCE_LOAD)
  · apply Or.inr
    apply Or.inl
    intro sourceTrace sourceResult sourceMem CALLSRC
    exact EXISTS ⟨sourceTrace, sourceResult, sourceMem, CALLSRC⟩

@[rocq_alias volatile_load_concrete_extends_backward]
theorem volatile_load_concrete_extends_backward
    (ge : Senv.t) (chunk : memory_chunk) (m : mem)
    (b : block) (ofs : ptrofs) (t' : trace) (v' : val) (m' : mem)
    (VLOADTGT : volatile_load ge chunk m' b ofs t' v')
    (MEXT : concrete_extends m m') :
    (∃ v, volatile_load ge chunk m b ofs t' v ∧
      val_intptr m' v v') ∨
    (∀ t v, ¬volatile_load ge chunk m b ofs t v) := by
  cases VLOADTGT with
  | volatile_load_vol id ev v VLPERM VOLATILE SYMBOL MATCH =>
      classical
      by_cases PERM : Mem.perm m b (Ptrofs.unsigned ofs) Cur Nonempty
      · exact Or.inl ⟨Val.load_result chunk v,
          volatile_load_vol chunk m b ofs id ev v PERM
            VOLATILE SYMBOL MATCH,
          val_intptr_refl m' _⟩
      · apply Or.inr
        intro t v LOAD
        exact PERM (volatile_load_perm ge chunk m b ofs t v LOAD)
  | volatile_load_nonvol v' NONVOLATILE LOADTGT =>
      classical
      cases LOADSRC : Mem.load chunk m b (Ptrofs.unsigned ofs) with
      | none =>
          apply Or.inr
          intro t v LOAD
          cases LOAD with
          | volatile_load_vol id ev v VLPERM VOL SYMBOL MATCH =>
              rw [NONVOLATILE] at VOL
              contradiction
          | volatile_load_nonvol v NONVOL LOAD =>
              rw [LOADSRC] at LOAD
              contradiction
      | some v =>
          obtain ⟨v'', LOADTGT', BIND⟩ := load_concrete_extends
            chunk m m' b (Ptrofs.unsigned ofs) v MEXT LOADSRC
          have VALUE : v'' = v' := Option.some.inj
            (LOADTGT'.symm.trans LOADTGT)
          subst v''
          exact Or.inl ⟨v,
            volatile_load_nonvol chunk m b ofs v NONVOLATILE LOADSRC,
            BIND⟩

@[rocq_alias volatile_load_inject_backward]
theorem volatile_load_inject_backward
    (ge1 ge2 : Senv.t) (f : meminj) (chunk : memory_chunk)
    (m : mem) (b : block) (ofs : ptrofs) (t : trace) (v' : val)
    (b' : block) (ofs' : ptrofs) (m' : mem)
    (SYMBOLS : symbols_inject f ge1 ge2)
    (VLOADTGT : volatile_load ge2 chunk m' b' ofs' t v')
    (ADDR_INJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs'))
    (MEM_INJECT : Mem.inject f m m') :
    (∃ v, volatile_load ge1 chunk m b ofs t v ∧
      Val.inject f v v') ∨
    (∀ t v, ¬volatile_load ge1 chunk m b ofs t v) := by
  cases VLOADTGT with
  | volatile_load_vol id ev targetValue TARGET_PERM TARGET_VOLATILE
      TARGET_SYMBOL TARGET_MATCH =>
      cases ADDR_INJECT with
      | inject_ptr _ _ _ _ delta MAP OFFSET =>
          have SOURCE_VOLATILE : ge1.block_is_volatile b = true := by
            rw [← SYMBOLS.2.2.2 b b' delta MAP]
            exact TARGET_VOLATILE
          have NO_SOURCE_LOAD
              (BAD_SYMBOL : ge1.find_symbol id ≠ some b) :
              ∀ sourceTrace sourceValue,
                ¬volatile_load ge1 chunk m b ofs sourceTrace sourceValue := by
            intro sourceTrace sourceValue SOURCE_LOAD
            cases SOURCE_LOAD with
            | volatile_load_vol sourceId sourceEv loadedValue SOURCE_PERM
                SOURCE_VOL SOURCE_SYMBOL SOURCE_MATCH =>
                rcases SYMBOLS.2.1 sourceId b b' delta MAP SOURCE_SYMBOL with
                  ⟨DELTA_ZERO, TARGET_SOURCE_SYMBOL⟩
                have ID_EQ : sourceId = id :=
                  ge2.find_symbol_injective sourceId id b'
                    TARGET_SOURCE_SYMBOL TARGET_SYMBOL
                subst sourceId
                exact BAD_SYMBOL SOURCE_SYMBOL
            | volatile_load_nonvol _ SOURCE_NONVOL SOURCE_MEMORY_LOAD =>
                rw [SOURCE_VOLATILE] at SOURCE_NONVOL
                contradiction
          cases SOURCE_SYMBOL_EQ : ge1.find_symbol id with
          | none =>
              apply Or.inr
              apply NO_SOURCE_LOAD
              intro FOUND
              rw [SOURCE_SYMBOL_EQ] at FOUND
              contradiction
          | some sourceBlock =>
              by_cases BLOCK_EQ : sourceBlock = b
              · subst sourceBlock
                rcases SYMBOLS.2.1 id b b' delta MAP SOURCE_SYMBOL_EQ with
                  ⟨DELTA_ZERO, TARGET_SYMBOL'⟩
                subst delta
                have OFFSET_EQ : ofs' = ofs := by
                  rw [OFFSET]
                  change Ptrofs.add ofs Ptrofs.zero = ofs
                  exact Ptrofs.add_zero ofs
                rcases eventval_match_inject_backward_aux f ge1 ge2
                    SYMBOLS ev (type_of_chunk chunk) targetValue
                    TARGET_MATCH with
                  ⟨sourceValue, SOURCE_MATCH, VALUE_INJECT⟩
                classical
                by_cases SOURCE_PERM :
                    Mem.perm m b (Ptrofs.unsigned ofs) Cur Nonempty
                · apply Or.inl
                  refine ⟨Val.load_result chunk sourceValue, ?_,
                    Val.load_result_inject f chunk sourceValue targetValue
                      VALUE_INJECT⟩
                  rw [OFFSET_EQ]
                  exact volatile_load_vol chunk m b ofs id ev sourceValue
                    SOURCE_PERM SOURCE_VOLATILE SOURCE_SYMBOL_EQ SOURCE_MATCH
                · apply Or.inr
                  intro sourceTrace sourceResult SOURCE_LOAD
                  exact SOURCE_PERM
                    (volatile_load_perm ge1 chunk m b ofs sourceTrace
                      sourceResult SOURCE_LOAD)
              · apply Or.inr
                apply NO_SOURCE_LOAD
                intro FOUND
                have : sourceBlock = b :=
                  Option.some.inj (SOURCE_SYMBOL_EQ.symm.trans FOUND)
                exact BLOCK_EQ this
  | volatile_load_nonvol _ TARGET_NONVOLATILE TARGET_LOAD =>
      have SOURCE_NONVOLATILE : ge1.block_is_volatile b = false := by
        cases ADDR_INJECT with
        | inject_ptr _ _ _ _ delta MAP OFFSET =>
            rw [← SYMBOLS.2.2.2 b b' delta MAP]
            exact TARGET_NONVOLATILE
      have TARGET_LOADV :
          Mem.loadv chunk m' (Vptr b' ofs') = some v' := by
        unfold Mem.loadv
        change Mem.load chunk m' b' (Ptrofs.unsigned ofs') = some v'
        exact TARGET_LOAD
      rcases Mem.loadv_inject_backward f m m' chunk
          (Vptr b ofs) (Vptr b' ofs') v' MEM_INJECT TARGET_LOADV
          ADDR_INJECT with SOURCE | SOURCE_FAIL
      · rcases SOURCE with ⟨sourceValue, SOURCE_LOADV, VALUE_INJECT⟩
        have SOURCE_LOAD :
            Mem.load chunk m b (Ptrofs.unsigned ofs) = some sourceValue := by
          exact SOURCE_LOADV
        apply Or.inl
        exact ⟨sourceValue,
          volatile_load_nonvol chunk m b ofs sourceValue
            SOURCE_NONVOLATILE SOURCE_LOAD,
          VALUE_INJECT⟩
      · apply Or.inr
        intro sourceTrace sourceValue SOURCE_LOAD
        cases SOURCE_LOAD with
        | volatile_load_vol sourceId sourceEv loadedValue SOURCE_PERM
            SOURCE_VOLATILE SOURCE_SYMBOL SOURCE_MATCH =>
            rw [SOURCE_NONVOLATILE] at SOURCE_VOLATILE
            contradiction
        | volatile_load_nonvol _ SOURCE_NONVOL SOURCE_MEMORY_LOAD =>
            have SOURCE_LOADV :
                Mem.loadv chunk m (Vptr b ofs) = some sourceValue := by
              exact SOURCE_MEMORY_LOAD
            rw [SOURCE_FAIL] at SOURCE_LOADV
            contradiction

@[rocq_alias volatile_load_inject_fail]
theorem volatile_load_inject_fail
    (ge1 ge2 : Senv.t) (f : meminj) (chunk : memory_chunk)
    (m : mem) (b : block) (ofs : ptrofs) (b' : block)
    (ofs' : ptrofs) (m' : mem)
    (SYMBOLS : symbols_inject f ge1 ge2)
    (FAILTGT : ∀ t v', ¬volatile_load ge2 chunk m' b' ofs' t v')
    (ADDR_INJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs'))
    (MEM_INJECT : Mem.inject f m m') :
    ∀ t v, ¬volatile_load ge1 chunk m b ofs t v := by
  intro t v SOURCE_LOAD
  rcases volatile_load_inject ge1 ge2 f chunk m b ofs t v b' ofs' m'
      SYMBOLS SOURCE_LOAD ADDR_INJECT MEM_INJECT with
    ⟨v', TARGET_LOAD, VALUE_INJECT⟩
  exact FAILTGT t v' TARGET_LOAD

private theorem volatile_load_sem_inject_backward
    (chunk : memory_chunk)
    (ge1 ge2 : Senv.t) (vargs : List val) (m1 : mem)
    (t : trace) (vres' : val) (m2' : mem) (f : meminj)
    (m1' : mem) (vargs' : List val)
    (SYMBOLS : symbols_inject f ge1 ge2)
    (CALLTGT : volatile_load_sem chunk ge2 vargs' m1' t vres' m2')
    (MEM_INJECT : Mem.inject f m1 m1')
    (ARGS_INJECT : Val.inject_list f vargs vargs') :
    (∃ vres m2,
      volatile_load_sem chunk ge1 vargs m1 t vres m2 ∧
      Val.inject f vres vres' ∧ Mem.inject f m2 m2') ∨
    (∀ t' vres m2,
      ¬volatile_load_sem chunk ge1 vargs m1 t' vres m2) := by
  cases CALLTGT with
  | volatile_load_sem_intro targetBlock targetOfs _ _ targetValue targetAddr
      TARGET_TOPTR TARGET_LOAD =>
      cases ARGS_INJECT with
      | inject_list_cons sourceAddr _ sourceTail _ ADDR_INJECT TAIL_INJECT =>
          cases TAIL_INJECT
          classical
          by_cases SOURCE_EXISTS :
              ∃ sourceTrace sourceResult sourceMem,
                volatile_load_sem chunk ge1 [sourceAddr] m1
                  sourceTrace sourceResult sourceMem
          · rcases SOURCE_EXISTS with
              ⟨sourceTrace, sourceResult, sourceMem, CALLSRC⟩
            cases CALLSRC with
            | volatile_load_sem_intro sourceBlock sourceOfs _ _ sourceValue _
                SOURCE_TOPTR SOURCE_LOAD =>
                rcases Mem.to_ptr_inject f m1 m2' MEM_INJECT
                    sourceAddr targetAddr ADDR_INJECT
                    (Vptr sourceBlock sourceOfs) SOURCE_TOPTR with
                  ⟨targetPtr, TARGET_PTR, PTR_INJECT⟩
                have PTR_EQ : targetPtr = Vptr targetBlock targetOfs :=
                  Option.some.inj (TARGET_PTR.symm.trans TARGET_TOPTR)
                subst targetPtr
                rcases volatile_load_inject_backward ge1 ge2 f chunk
                    m1 sourceBlock sourceOfs t vres' targetBlock
                    targetOfs m2' SYMBOLS TARGET_LOAD PTR_INJECT MEM_INJECT with
                  SOURCE | SOURCE_FAIL
                · rcases SOURCE with
                    ⟨sourceValue', SOURCE_LOAD', VALUE_INJECT⟩
                  apply Or.inl
                  refine ⟨sourceValue', m1, ?_, VALUE_INJECT, MEM_INJECT⟩
                  exact volatile_load_sem_intro sourceBlock sourceOfs m1 t
                    sourceValue' sourceAddr SOURCE_TOPTR SOURCE_LOAD'
                · exact False.elim
                    (SOURCE_FAIL sourceTrace sourceResult SOURCE_LOAD)
          · apply Or.inr
            intro sourceTrace sourceResult sourceMem CALLSRC
            exact SOURCE_EXISTS
              ⟨sourceTrace, sourceResult, sourceMem, CALLSRC⟩

private theorem volatile_load_sem_inject_progress
    (chunk : memory_chunk)
    (ge1 ge2 : Senv.t) (vargs : List val) (m1 : mem)
    (t : trace) (vres : val) (m2 : mem) (f : meminj)
    (m1' : mem) (vargs' : List val)
    (SYMBOLS : symbols_inject f ge1 ge2)
    (CALLSRC : volatile_load_sem chunk ge1 vargs m1 t vres m2)
    (MEM_INJECT : Mem.inject f m1 m1')
    (ARGS_INJECT : Val.inject_list f vargs vargs') :
    ∃ t' vres' m2',
      volatile_load_sem chunk ge2 vargs' m1' t' vres' m2' := by
  cases CALLSRC with
  | volatile_load_sem_intro sourceBlock sourceOfs _ _ sourceValue sourceAddr
      SOURCE_TOPTR SOURCE_LOAD =>
      cases ARGS_INJECT with
      | inject_list_cons _ targetAddr _ targetTail ADDR_INJECT TAIL_INJECT =>
          cases TAIL_INJECT
          rcases Mem.to_ptr_inject f m1 m1' MEM_INJECT
              sourceAddr targetAddr ADDR_INJECT
              (Vptr sourceBlock sourceOfs) SOURCE_TOPTR with
            ⟨targetPtr, TARGET_TOPTR, PTR_INJECT⟩
          cases PTR_INJECT with
          | inject_ptr _ _ targetBlock targetOfs delta MAP OFFSET =>
              rcases volatile_load_inject ge1 ge2 f chunk m1 sourceBlock
                  sourceOfs t vres targetBlock targetOfs m1'
                  SYMBOLS SOURCE_LOAD
                  (Val.inject_ptr sourceBlock sourceOfs targetBlock targetOfs
                    delta MAP OFFSET)
                  MEM_INJECT with
                ⟨targetValue, TARGET_LOAD, VALUE_INJECT⟩
              exact ⟨t, targetValue, m1',
                volatile_load_sem_intro targetBlock targetOfs m1' t
                  targetValue targetAddr TARGET_TOPTR TARGET_LOAD⟩

@[rocq_alias volatile_store_sem]
inductive volatile_store_sem (chunk : memory_chunk) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | volatile_store_sem_intro
      (b : block) (ofs : ptrofs) (m1 : mem) (v : val)
      (t : trace) (m2 : mem) (addr : val)
      (TOPTR : Mem.to_ptr addr m1 = some (Vptr b ofs))
      (STORE : volatile_store ge chunk m1 b ofs v t m2) :
      volatile_store_sem chunk ge [addr, v] m1 t Vundef m2

export volatile_store_sem (volatile_store_sem_intro)

@[rocq_alias volatile_store_preserved]
theorem volatile_store_preserved (ge1 ge2 : Senv.t) (chunk : memory_chunk)
    (m1 : mem) (b : block) (ofs : ptrofs) (v : val) (t : trace)
    (m2 : mem) (EQUIV : Senv.equiv ge1 ge2)
    (STORE : volatile_store ge1 chunk m1 b ofs v t m2) :
    volatile_store ge2 chunk m1 b ofs v t m2 := by
  rcases EQUIV with ⟨SYMBOLS, PUBLIC, VOLATILE⟩
  cases STORE with
  | volatile_store_vol =>
      rename_i id ev VLPERM VOL SYMBOL MATCH
      apply volatile_store_vol chunk m1 b ofs id ev v VLPERM
      · rw [VOLATILE b]
        exact VOL
      · rw [SYMBOLS id]
        exact SYMBOL
      · exact eventval_match_preserved ge1 ge2 PUBLIC SYMBOLS
          ev (type_of_chunk chunk) (Val.load_result chunk v) MATCH
  | volatile_store_nonvol =>
      rename_i NONVOL STORE
      apply volatile_store_nonvol chunk m1 b ofs v m2
      · rw [VOLATILE b]
        exact NONVOL
      · exact STORE

private theorem inject_separated_refl (f : meminj) (m1 m2 : mem) :
    inject_separated f f m1 m2 := by
  intro b1 b2 delta NONE SOME
  rw [NONE] at SOME
  contradiction

@[rocq_alias volatile_store_inject]
theorem volatile_store_inject (ge1 ge2 : Senv.t) (f : meminj)
    (chunk : memory_chunk) (m1 : mem) (b : block) (ofs : ptrofs)
    (v : val) (t : trace) (m2 m1' : mem) (b' : block)
    (ofs' : ptrofs) (v' : val)
    (SYMBOLS : symbols_inject f ge1 ge2)
    (STORE : volatile_store ge1 chunk m1 b ofs v t m2)
    (ADDR_INJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs'))
    (VALUE_INJECT : Val.inject f v v')
    (MEM_INJECT : Mem.inject f m1 m1') :
    ∃ m2',
      volatile_store ge2 chunk m1' b' ofs' v' t m2' ∧
      Mem.inject f m2 m2' ∧
      Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
      Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' := by
  cases STORE with
  | volatile_store_vol =>
      rename_i id ev VLPERM VOLATILE SYMBOL MATCH
      cases ADDR_INJECT with
      | inject_ptr _ _ _ _ delta MAP OFFSET =>
          rcases SYMBOLS.2.1 id b b' delta MAP SYMBOL with
            ⟨DELTA_ZERO, TARGET_SYMBOL⟩
          subst delta
          have OFFSET_EQ : ofs' = ofs := by
            rw [OFFSET]
            change Ptrofs.add ofs Ptrofs.zero = ofs
            exact Ptrofs.add_zero ofs
          have TARGET_PERM :
              Mem.perm m1' b' (Ptrofs.unsigned ofs) Cur Nonempty := by
            have INJECTED := Mem.perm_inject f m1 m1' b b' 0
              (Ptrofs.unsigned ofs) Cur Nonempty MAP MEM_INJECT VLPERM
            simpa only [_root_.Int.add_zero] using INJECTED
          have TARGET_VOLATILE : ge2.block_is_volatile b' = true := by
            rw [SYMBOLS.2.2.2 b b' 0 MAP]
            exact VOLATILE
          have TARGET_MATCH : eventval_match ge2 ev (type_of_chunk chunk)
              (Val.load_result chunk v') :=
            eventval_match_inject f ge1 ge2 SYMBOLS ev
              (type_of_chunk chunk) (Val.load_result chunk v)
              (Val.load_result chunk v') MATCH
              (Val.load_result_inject f chunk v v' VALUE_INJECT)
          refine ⟨m1', ?_, MEM_INJECT,
            Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _⟩
          rw [OFFSET_EQ]
          exact volatile_store_vol chunk m1' b' ofs id ev v'
            TARGET_PERM TARGET_VOLATILE TARGET_SYMBOL TARGET_MATCH
  | volatile_store_nonvol =>
      rename_i NONVOLATILE STORE
      cases ADDR_INJECT with
      | inject_ptr _ _ _ _ delta MAP OFFSET =>
          have SOURCE_VALID := Mem.store_valid_access_3 chunk m1 b
            (Ptrofs.unsigned ofs) v m2 STORE
          have SOURCE_NONEMPTY :
              Mem.perm m1 b (Ptrofs.unsigned ofs) Cur Nonempty :=
            Mem.perm_implies m1 b (Ptrofs.unsigned ofs) Cur Writable
              Nonempty (SOURCE_VALID.1 (Ptrofs.unsigned ofs) (le_refl _)
                (by have POS := size_chunk_pos chunk; omega))
              (perm_any_N Writable)
          have ADDRESS := Mem.address_inject f m1 m1' b ofs b' delta
            Nonempty MEM_INJECT SOURCE_NONEMPTY MAP
          have TARGET_OFFSET :
              Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs + delta := by
            rw [OFFSET]
            exact ADDRESS
          rcases Mem.store_mapped_inject f chunk m1 b
              (Ptrofs.unsigned ofs) v m2 m1' b' delta v'
              MEM_INJECT STORE MAP VALUE_INJECT with
            ⟨m2', TARGET_STORE, FINAL_INJECT⟩
          have TARGET_NONVOLATILE : ge2.block_is_volatile b' = false := by
            rw [SYMBOLS.2.2.2 b b' delta MAP]
            exact NONVOLATILE
          refine ⟨m2', ?_, FINAL_INJECT, ?_, ?_⟩
          · apply volatile_store_nonvol chunk m1' b' ofs' v' m2'
            · exact TARGET_NONVOLATILE
            · rw [TARGET_OFFSET]
              exact TARGET_STORE
          · apply Mem.store_unchanged_on (loc_unmapped f) chunk m1 b
              (Ptrofs.unsigned ofs) v m2 STORE
            intro i LOWER UPPER UNMAPPED
            unfold loc_unmapped at UNMAPPED
            rw [MAP] at UNMAPPED
            contradiction
          · apply Mem.store_unchanged_on (loc_out_of_reach f m1) chunk
              m1' b' (Ptrofs.unsigned ofs + delta) v' m2' TARGET_STORE
            intro i LOWER UPPER OUT_OF_REACH
            apply OUT_OF_REACH b delta MAP
            apply Mem.perm_cur_max
            apply Mem.perm_implies m1 b (i - delta) Cur Writable Nonempty
            · exact SOURCE_VALID.1 (i - delta) (by omega) (by omega)
            · exact perm_any_N Writable

@[rocq_alias volatile_store_extends]
theorem volatile_store_extends (ge : Senv.t) (chunk : memory_chunk)
    (m1 : mem) (b : block) (ofs : ptrofs) (v1 : val)
    (t : trace) (m2 m1' : mem) (v2 : val)
    (STORE : volatile_store ge chunk m1 b ofs v1 t m2)
    (MEXT : Mem.extends m1 m1') (LESS : Val.lessdef v1 v2) :
    ∃ m2', volatile_store ge chunk m1' b ofs v2 t m2' ∧
      Mem.extends m2 m2' ∧
      Mem.unchanged_on (loc_out_of_bounds m1) m1' m2' := by
  cases STORE with
  | volatile_store_vol =>
      rename_i id ev VLPERM VOLATILE SYMBOL MATCH
      refine ⟨m1', ?_, MEXT, Mem.unchanged_on_refl _ _⟩
      apply volatile_store_vol chunk m1' b ofs id ev v2
      · exact Mem.perm_extends m1 m1' b (Ptrofs.unsigned ofs)
          Cur Nonempty MEXT VLPERM
      · exact VOLATILE
      · exact SYMBOL
      · apply eventval_match_lessdef ge ev (type_of_chunk chunk)
          (Val.load_result chunk v1) (Val.load_result chunk v2) MATCH
        exact Val.load_result_lessdef chunk v1 v2 LESS
  | volatile_store_nonvol =>
      rename_i NONVOLATILE SOURCE_STORE
      rcases Mem.store_within_extends chunk m1 m1' b
          (Ptrofs.unsigned ofs) v1 m2 v2 MEXT SOURCE_STORE LESS with
        ⟨m2', TARGET_STORE, FINAL_EXTENDS⟩
      refine ⟨m2', ?_, FINAL_EXTENDS, ?_⟩
      · exact volatile_store_nonvol chunk m1' b ofs v2 m2'
          NONVOLATILE TARGET_STORE
      · apply Mem.store_unchanged_on (loc_out_of_bounds m1)
          chunk m1' b (Ptrofs.unsigned ofs) v2 m2' TARGET_STORE
        intro i HLO HHI OUT_OF_BOUNDS
        apply OUT_OF_BOUNDS
        apply Mem.perm_cur_max
        apply Mem.perm_implies m1 b i Cur Writable Nonempty
        · exact (Mem.store_valid_access_3 chunk m1 b
            (Ptrofs.unsigned ofs) v1 m2 SOURCE_STORE).1 i HLO HHI
        · exact perm_any_N Writable

@[rocq_alias volatile_store_perm]
theorem volatile_store_perm (ge : Senv.t) (chunk : memory_chunk)
    (m : mem) (b : block) (ofs : ptrofs) (t : trace) (v : val)
    (m' : mem) (STORE : volatile_store ge chunk m b ofs v t m') :
    Mem.perm m b (Ptrofs.unsigned ofs) Cur Nonempty := by
  cases STORE with
  | volatile_store_vol =>
      rename_i id ev VLPERM VOLATILE SYMBOL MATCH
      exact VLPERM
  | volatile_store_nonvol =>
      rename_i NONVOLATILE STORE
      have ACCESS := Mem.store_valid_access_3 chunk m b
        (Ptrofs.unsigned ofs) v m' STORE
      have WRITABLE := ACCESS.1 (Ptrofs.unsigned ofs) (by omega)
        (by have := size_chunk_pos chunk; omega)
      exact Mem.perm_implies m b (Ptrofs.unsigned ofs) Cur
        Writable Nonempty WRITABLE (perm_any_N Writable)

@[rocq_alias unchanged_on_readonly]
theorem unchanged_on_readonly (m1 m2 : mem) (b : block)
    (ofs n : _root_.Int) (bytes : List memval)
    (UNCHANGED : Mem.unchanged_on (loc_not_writable m1) m1 m2)
    (VALID : Mem.valid_block m1 b)
    (LOAD : Mem.loadbytes m2 b ofs n = some bytes)
    (READONLY : ∀ i, ofs ≤ i ∧ i < ofs + n →
      ¬Mem.perm m1 b i Max Writable) :
    Mem.loadbytes m1 b ofs n = some bytes := by
  rw [← LOAD]
  symm
  exact Mem.loadbytes_unchanged_on_1
    (loc_not_writable m1) m1 m2 b ofs n UNCHANGED VALID
    (by
      intro i HLO HHI
      exact READONLY i ⟨HLO, HHI⟩)

@[rocq_alias volatile_store_readonly]
theorem volatile_store_readonly (ge : Senv.t) (chunk : memory_chunk)
    (m1 : mem) (b : block) (ofs : ptrofs) (v : val) (t : trace)
    (m2 : mem) (STORE : volatile_store ge chunk m1 b ofs v t m2) :
    Mem.unchanged_on (loc_not_writable m1) m1 m2 := by
  cases STORE with
  | volatile_store_vol => exact Mem.unchanged_on_refl _ _
  | volatile_store_nonvol =>
      rename_i NONVOL STORE
      apply Mem.store_unchanged_on
        (loc_not_writable m1) chunk m1 b (Ptrofs.unsigned ofs) v m2 STORE
      intro i HLO HHI HNOTWRITABLE
      apply HNOTWRITABLE
      apply Mem.perm_cur_max
      exact (Mem.store_valid_access_3 chunk m1 b
        (Ptrofs.unsigned ofs) v m2 STORE).1 i HLO HHI

@[rocq_alias extcall_malloc_sem]
inductive extcall_malloc_sem (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_malloc_sem_intro
      (sz : ptrofs) (m m' : mem) (b : block) (m'' : mem)
      (ALLOC : Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m', b))
      (STORE : Mem.store Mptr m' b (- size_chunk Mptr) (Vptrofs sz) = some m'') :
      extcall_malloc_sem ge [Vptrofs sz] m E0 (Vptr b Ptrofs.zero) m''

export extcall_malloc_sem (extcall_malloc_sem_intro)

@[rocq_alias extcall_free_sem]
inductive extcall_free_sem (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_free_sem_ptr
      (b : block) (lo sz : ptrofs) (m m' : mem) (addr : val)
      (TOPTR : Mem.to_ptr addr m = some (Vptr b lo))
      (LOAD : Mem.load Mptr m b
        (Ptrofs.unsigned lo - size_chunk Mptr) = some (Vptrofs sz))
      (POSITIVE : Ptrofs.unsigned sz > 0)
      (FREE : Mem.free m b (Ptrofs.unsigned lo - size_chunk Mptr)
        (Ptrofs.unsigned lo + Ptrofs.unsigned sz) = some m') :
      extcall_free_sem ge [addr] m E0 Vundef m'
  | extcall_free_sem_null (m : mem) :
      extcall_free_sem ge [Vnullptr] m E0 Vundef m

export extcall_free_sem (extcall_free_sem_ptr extcall_free_sem_null)

@[rocq_alias extcall_memcpy_sem]
inductive extcall_memcpy_sem (sz al : Int) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_memcpy_sem_intro
      (bdst : block) (odst : ptrofs) (bsrc : block) (osrc : ptrofs)
      (m : mem) (bytes : List memval) (m' : mem) (addr addr' : val)
      (SZ : sz > 0)
      (TOPTR1 : Mem.to_ptr addr m = some (Vptr bdst odst))
      (TOPTR2 : Mem.to_ptr addr' m = some (Vptr bsrc osrc))
      (ALIGN : al = 1 ∨ al = 2 ∨ al = 4 ∨ al = 8)
      (NONNEG : sz ≥ 0) (SIZE_ALIGNED : al ∣ sz)
      (SRC_ALIGNED : sz > 0 → al ∣ Ptrofs.unsigned osrc)
      (DST_ALIGNED : sz > 0 → al ∣ Ptrofs.unsigned odst)
      (DISJOINT : bsrc ≠ bdst ∨
        Ptrofs.unsigned osrc = Ptrofs.unsigned odst ∨
        Ptrofs.unsigned osrc + sz ≤ Ptrofs.unsigned odst ∨
        Ptrofs.unsigned odst + sz ≤ Ptrofs.unsigned osrc)
      (LOAD : Mem.loadbytes m bsrc (Ptrofs.unsigned osrc) sz = some bytes)
      (STORE : Mem.storebytes m bdst (Ptrofs.unsigned odst) bytes = some m') :
      extcall_memcpy_sem sz al ge [addr, addr'] m E0 Vundef m'
  | extcall_memcpy_sem_zero (m : mem) (addr addr' : val)
      (SZ : sz = 0) :
      extcall_memcpy_sem sz al ge [addr, addr'] m E0 Vundef m

export extcall_memcpy_sem
  (extcall_memcpy_sem_intro extcall_memcpy_sem_zero)

@[rocq_alias extcall_annot_sem]
inductive extcall_annot_sem (text : String) (targs : List typ) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_annot_sem_intro (vargs : List val) (m : mem)
      (args : List eventval)
      (MATCH : eventval_list_match ge args targs vargs) :
      extcall_annot_sem text targs ge vargs m
        [Event_annot text args] Vundef m

export extcall_annot_sem (extcall_annot_sem_intro)

@[rocq_alias extcall_annot_val_sem]
inductive extcall_annot_val_sem (text : String) (targ : typ) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_annot_val_sem_intro (varg : val) (m : mem) (arg : eventval)
      (MATCH : eventval_match ge arg targ varg) :
      extcall_annot_val_sem text targ ge [varg] m
        [Event_annot text [arg]] varg m

export extcall_annot_val_sem (extcall_annot_val_sem_intro)

@[rocq_alias extcall_debug_sem]
inductive extcall_debug_sem (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_debug_sem_intro (vargs : List val) (m : mem) :
      extcall_debug_sem ge vargs m E0 Vundef m

export extcall_debug_sem (extcall_debug_sem_intro)

@[rocq_alias known_builtin_sem]
inductive known_builtin_sem (bf : builtin_function) (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | known_builtin_sem_intro (vargs : List val) (vres : val) (m : mem)
      (SEM : builtin_function_sem bf vargs = some vres) :
      known_builtin_sem bf ge vargs m E0 vres m

export known_builtin_sem (known_builtin_sem_intro)

@[rocq_alias extcall_capture_sem]
inductive extcall_capture_sem (ge : Senv.t) :
    List val → mem → trace → val → mem → Prop where
  | extcall_capture_sem_intro
      (b : block) (m m' : mem) (addr : _root_.Int) (ofs : ptrofs) (v : val)
      (CAPTURE : Mem.capture m b addr m')
      (RET : v = if Archi.ptr64 then
        Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
        else Vint (Int.repr (addr + Ptrofs.unsigned ofs))) :
      extcall_capture_sem ge [Vptr b ofs] m E0 v m'
  | extcall_capture_sem_fail
      (b : block) (m : mem) (ofs : ptrofs)
      (OOM : Mem.capture_oom m b) :
      extcall_capture_sem ge [Vptr b ofs] m [Event_pterm] Vundef m
  | extcall_capture_int
      (PTRSZ : Archi.ptr64 = false) (m : mem) (n : int) :
      extcall_capture_sem ge [Vint n] m E0 (Vint n) m
  | extcall_capture_long
      (PTRSZ : Archi.ptr64 = true) (m : mem) (n : int64) :
      extcall_capture_sem ge [Vlong n] m E0 (Vlong n) m

export extcall_capture_sem
  (extcall_capture_sem_intro extcall_capture_sem_fail
    extcall_capture_int extcall_capture_long)

@[rocq_alias capture_extends_backward]
theorem capture_extends_backward (m1 : mem) (b : block)
    (addr : _root_.Int) (m1' m2' : mem)
    (CAPTGT : Mem.capture m1' b addr m2')
    (MEXT : Mem.extends m1 m1') :
    ∃ m2,
      Mem.capture m1 b addr m2 ∧
      Mem.extends m2 m2' ∧
      Mem.unchanged_on (loc_out_of_bounds m1) m1' m2' := by
  rcases Mem.capture_extends_backward m1 m2' m1' b addr CAPTGT MEXT with
    ⟨m2, CAPSRC, MEXT'⟩
  exact ⟨m2, CAPSRC, MEXT',
    Mem.capture_unchanged_on (loc_out_of_bounds m1)
      m1' b addr m2' CAPTGT⟩

private theorem extcall_capture_mem_extends_backward :
    ∀ ge vargs m1 t vres' m2' m1' vargs',
      extcall_capture_sem ge vargs' m1' t vres' m2' →
      Mem.extends m1 m1' →
      Val.lessdef_list vargs vargs' →
      (∃ vres m2,
        extcall_capture_sem ge vargs m1 t vres m2 ∧
        Val.lessdef vres vres' ∧
        Mem.extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
      (∀ t' vres m2,
        ¬extcall_capture_sem ge vargs m1 t' vres m2) ∨
      (¬trace_intact t ∧
        ∃ t' vres1 m21,
          extcall_capture_sem ge vargs m1 t' vres1 m21 ∧
          ∃ tl, t' = trace_cut_pterm t ++ tl) := by
  intro ge vargs m1 t vres' m2' m1' vargs' CALLTGT MEXT ARGS
  cases CALLTGT with
  | extcall_capture_sem_intro b _ _ addr ofs targetResult TARGET_CAPTURE RET =>
      cases ARGS with
      | lessdef_list_cons sourceArg _ sourceTail _ HEAD TAIL =>
          cases TAIL
          cases HEAD with
          | lessdef_refl =>
              rcases capture_extends_backward m1 b addr m1' m2'
                  TARGET_CAPTURE MEXT with
                ⟨sourceMem, SOURCE_CAPTURE, MEXT', UNCHANGED⟩
              let sourceResult := if Archi.ptr64 then
                Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
                else Vint (Int.repr (addr + Ptrofs.unsigned ofs))
              apply Or.inl
              refine ⟨sourceResult, sourceMem, ?_, ?_, MEXT', UNCHANGED⟩
              · exact extcall_capture_sem_intro b m1 sourceMem addr ofs
                  sourceResult SOURCE_CAPTURE rfl
              · rw [RET]
                exact Val.lessdef_refl sourceResult
          | lessdef_undef =>
              apply Or.inr
              apply Or.inl
              intro sourceTrace sourceResult sourceMem CALLSRC
              cases CALLSRC
  | extcall_capture_sem_fail b _ ofs TARGET_OOM =>
      cases ARGS with
      | lessdef_list_cons sourceArg _ sourceTail _ HEAD TAIL =>
          cases TAIL
          cases HEAD with
          | lessdef_refl =>
              have SOURCE_VALID : Mem.valid_block m1 b :=
                (Mem.valid_block_extends m1 m2' b MEXT).mpr TARGET_OOM.1
              classical
              by_cases EXISTS : ∃ sourceAddr sourceMem,
                  Mem.capture m1 b sourceAddr sourceMem
              · rcases EXISTS with ⟨sourceAddr, sourceMem, SOURCE_CAPTURE⟩
                let sourceResult := if Archi.ptr64 then
                  Vlong (Int64.repr
                    (sourceAddr + Ptrofs.unsigned ofs))
                  else Vint (Int.repr
                    (sourceAddr + Ptrofs.unsigned ofs))
                apply Or.inr
                apply Or.inr
                refine ⟨?_, E0, sourceResult, sourceMem, ?_, [], ?_⟩
                · simp [trace_intact]
                · exact extcall_capture_sem_intro b m1 sourceMem
                    sourceAddr ofs sourceResult SOURCE_CAPTURE rfl
                · rfl
              · have SOURCE_OOM : Mem.capture_oom m1 b := by
                  refine ⟨SOURCE_VALID, ?_⟩
                  intro sourceAddr sourceMem SOURCE_CAPTURE
                  exact EXISTS ⟨sourceAddr, sourceMem, SOURCE_CAPTURE⟩
                apply Or.inr
                apply Or.inr
                refine ⟨?_, [Event_pterm], Vundef, m1, ?_,
                  [Event_pterm], ?_⟩
                · simp [trace_intact]
                · exact extcall_capture_sem_fail b m1 ofs SOURCE_OOM
                · rfl
          | lessdef_undef =>
              apply Or.inr
              apply Or.inl
              intro sourceTrace sourceResult sourceMem CALLSRC
              cases CALLSRC
  | extcall_capture_int PTRSZ _ n =>
      cases ARGS with
      | lessdef_list_cons sourceArg _ sourceTail _ HEAD TAIL =>
          cases TAIL
          cases HEAD with
          | lessdef_refl =>
              apply Or.inl
              exact ⟨Vint n, m1, extcall_capture_int PTRSZ m1 n,
                Val.lessdef_refl _, MEXT, Mem.unchanged_on_refl _ _⟩
          | lessdef_undef =>
              apply Or.inr
              apply Or.inl
              intro sourceTrace sourceResult sourceMem CALLSRC
              cases CALLSRC
  | extcall_capture_long PTRSZ _ n =>
      cases ARGS with
      | lessdef_list_cons sourceArg _ sourceTail _ HEAD TAIL =>
          cases TAIL
          cases HEAD with
          | lessdef_refl =>
              apply Or.inl
              exact ⟨Vlong n, m1, extcall_capture_long PTRSZ m1 n,
                Val.lessdef_refl _, MEXT, Mem.unchanged_on_refl _ _⟩
          | lessdef_undef =>
              apply Or.inr
              apply Or.inl
              intro sourceTrace sourceResult sourceMem CALLSRC
              cases CALLSRC

private theorem extcall_capture_mem_extends_backward_progress :
    ∀ ge vargs m1 t vres m2 m1' vargs',
      extcall_capture_sem ge vargs m1 t vres m2 →
      Mem.extends m1 m1' →
      Val.lessdef_list vargs vargs' →
      ∃ t' vres' m2', extcall_capture_sem ge vargs' m1' t' vres' m2' := by
  intro ge vargs m1 t vres m2 m1' vargs' CALLSRC MEXT ARGS
  cases CALLSRC with
  | extcall_capture_sem_intro b _ _ addr ofs v CAPTURE RET =>
      cases ARGS with
      | lessdef_list_cons _ targetArg _ tail HEAD TAIL =>
          cases TAIL
          cases HEAD
          rcases Mem.capture_extends_backward_progress
              m1 b addr m1' m2 MEXT CAPTURE with
            TARGET_CAPTURE | TARGET_OOM
          · rcases TARGET_CAPTURE with ⟨targetMem, targetAddr, CAPTURE'⟩
            let targetResult := if Archi.ptr64 then
              Vlong (Int64.repr (targetAddr + Ptrofs.unsigned ofs))
              else Vint (Int.repr (targetAddr + Ptrofs.unsigned ofs))
            exact ⟨E0, targetResult, targetMem,
              extcall_capture_sem_intro b m1' targetMem targetAddr ofs
                targetResult CAPTURE' rfl⟩
          · exact ⟨[Event_pterm], Vundef, m1',
              extcall_capture_sem_fail b m1' ofs TARGET_OOM⟩
  | extcall_capture_sem_fail b _ ofs SOURCE_OOM =>
      cases ARGS with
      | lessdef_list_cons _ targetArg _ tail HEAD TAIL =>
          cases TAIL
          cases HEAD
          have TARGET_VALID : Mem.valid_block m1' b :=
            (Mem.valid_block_extends m1 m1' b MEXT).mp SOURCE_OOM.1
          classical
          by_cases EXISTS : ∃ targetMem targetAddr,
              Mem.capture m1' b targetAddr targetMem
          · rcases EXISTS with ⟨targetMem, targetAddr, CAPTURE⟩
            let targetResult := if Archi.ptr64 then
              Vlong (Int64.repr (targetAddr + Ptrofs.unsigned ofs))
              else Vint (Int.repr (targetAddr + Ptrofs.unsigned ofs))
            exact ⟨E0, targetResult, targetMem,
              extcall_capture_sem_intro b m1' targetMem targetAddr ofs
                targetResult CAPTURE rfl⟩
          · have TARGET_OOM : Mem.capture_oom m1' b := by
              refine ⟨TARGET_VALID, ?_⟩
              intro targetAddr targetMem CAPTURE
              exact EXISTS ⟨targetMem, targetAddr, CAPTURE⟩
            exact ⟨[Event_pterm], Vundef, m1',
              extcall_capture_sem_fail b m1' ofs TARGET_OOM⟩
  | extcall_capture_int PTRSZ _ n =>
      cases ARGS with
      | lessdef_list_cons _ targetArg _ tail HEAD TAIL =>
          cases TAIL
          cases HEAD
          exact ⟨E0, Vint n, m1', extcall_capture_int PTRSZ m1' n⟩
  | extcall_capture_long PTRSZ _ n =>
      cases ARGS with
      | lessdef_list_cons _ targetArg _ tail HEAD TAIL =>
          cases TAIL
          cases HEAD
          exact ⟨E0, Vlong n, m1', extcall_capture_long PTRSZ m1' n⟩

@[rocq_alias capture_injects_backward]
theorem capture_injects_backward
    (m1' : mem) (b' : block) (m2' : mem) (f : meminj)
    (m1 : mem) (b : block) (ofs ofs' : ptrofs)
    (delta addr : _root_.Int)
    (MAP : f b = some (b', delta))
    (CAPTGT : Mem.capture m1' b' (addr - delta) m2')
    (MEM_INJECT : Mem.inject f m1 m1')
    (VALUE_INJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs')) :
    ∃ f' m2,
      Mem.capture m1 b addr m2 ∧
      Mem.inject f' m2 m2' ∧
      Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
      Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
      inject_incr f f' ∧ inject_separated f f' m1 m1' := by
  rcases Mem.capture_inject_backward m1 m2' m1' f b b' addr delta
      MEM_INJECT CAPTGT MAP with
    ⟨m2, CAPSRC, FINAL_INJECT⟩
  refine ⟨f, m2, CAPSRC, FINAL_INJECT,
    Mem.capture_unchanged_on (loc_unmapped f) m1 b addr m2 CAPSRC,
    Mem.capture_unchanged_on (loc_out_of_reach f m1)
      m1' b' (addr - delta) m2' CAPTGT,
    inject_incr_refl f, ?_⟩
  intro source target displacement NONE SOME
  rw [NONE] at SOME
  contradiction

@[rocq_alias capture_injects_backward_progress]
theorem capture_injects_backward_progress
    (m1 : mem) (b : block) (addr : _root_.Int) (m1' : mem)
    (f : meminj) (m2 : mem) (b' : block) (ofs ofs' : ptrofs)
    (delta : _root_.Int)
    (MAP : f b = some (b', delta))
    (CAPSRC : Mem.capture m1 b addr m2)
    (MEM_INJECT : Mem.inject f m1 m1')
    (VALUE_INJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs')) :
    (∃ m2' addr', Mem.capture m1' b' addr' m2') ∨
      Mem.capture_oom m1' b' := by
  exact Mem.capture_injects_backward_progress m1 b addr m1' f m2 b'
    delta MEM_INJECT CAPSRC MAP

private theorem capture_result_inject
    (f f' : meminj) (m1 m2 m1' m2' : mem)
    (b b' : block) (ofs ofs' : ptrofs)
    (addr addr' : _root_.Int)
    (CAPSRC : Mem.capture m1 b addr m2)
    (CAPTGT : Mem.capture m1' b' addr' m2')
    (FINAL_INJECT : Mem.inject f' m2 m2')
    (INCR : inject_incr f f')
    (PTR_INJECT : Val.inject f (Vptr b ofs) (Vptr b' ofs')) :
    Val.inject f'
      (if Archi.ptr64 then
        Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
      else Vint (Int.repr (addr + Ptrofs.unsigned ofs)))
      (if Archi.ptr64 then
        Vlong (Int64.repr (addr' + Ptrofs.unsigned ofs'))
      else Vint (Int.repr (addr' + Ptrofs.unsigned ofs'))) := by
  let sourceResult := if Archi.ptr64 then
    Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
    else Vint (Int.repr (addr + Ptrofs.unsigned ofs))
  let targetResult := if Archi.ptr64 then
    Vlong (Int64.repr (addr' + Ptrofs.unsigned ofs'))
    else Vint (Int.repr (addr' + Ptrofs.unsigned ofs'))
  have SOURCE_CONCRETE : PTree.get b m2.mem_concrete = some addr :=
    Mem.capture_concrete m1 b addr m2 CAPSRC
  have TARGET_CONCRETE : PTree.get b' m2'.mem_concrete = some addr' :=
    Mem.capture_concrete m1' b' addr' m2' CAPTGT
  have SOURCE_TO_INT :
      Mem.to_int (Vptr b ofs) m2 = some sourceResult := by
    have SOURCE_PTR :
        Mem.ptr2int b (Ptrofs.unsigned ofs) m2 =
          some (addr + Ptrofs.unsigned ofs) := by
      unfold Mem.ptr2int
      rw [SOURCE_CONCRETE]
      rfl
    change Mem.ptr2int_v (Vptr b ofs) m2 = some sourceResult
    simp only [Mem.ptr2int_v, SOURCE_PTR]
    rfl
  have TARGET_TO_INT :
      Mem.to_int (Vptr b' ofs') m2' = some targetResult := by
    have TARGET_PTR :
        Mem.ptr2int b' (Ptrofs.unsigned ofs') m2' =
          some (addr' + Ptrofs.unsigned ofs') := by
      unfold Mem.ptr2int
      rw [TARGET_CONCRETE]
      rfl
    change Mem.ptr2int_v (Vptr b' ofs') m2' = some targetResult
    simp only [Mem.ptr2int_v, TARGET_PTR]
    rfl
  have FINAL_PTR_INJECT :
      Val.inject f' (Vptr b ofs) (Vptr b' ofs') :=
    val_inject_incr f f' (Vptr b ofs) (Vptr b' ofs') INCR PTR_INJECT
  rcases Mem.to_int_inject f' m2 m2' FINAL_INJECT
      (Vptr b ofs) (Vptr b' ofs') FINAL_PTR_INJECT sourceResult
      SOURCE_TO_INT with
    ⟨result, RESULT_TO_INT, RESULT_INJECT⟩
  have RESULT_EQ : result = targetResult :=
    Option.some.inj (RESULT_TO_INT.symm.trans TARGET_TO_INT)
  subst result
  exact RESULT_INJECT

/- These abstract external-world semantics and their property axioms are the
four corresponding assumptions in the Coq baseline.  Their introduction here
was explicitly authorized. -/
@[rocq_alias external_functions_sem]
axiom external_functions_sem : String → signature → extcall_sem

@[rocq_alias external_functions_properties]
axiom external_functions_properties (id : String) (sg : signature) :
  extcall_properties_backward (external_functions_sem id sg) sg

@[rocq_alias inline_assembly_sem]
axiom inline_assembly_sem : String → signature → extcall_sem

@[rocq_alias inline_assembly_properties]
axiom inline_assembly_properties (id : String) (sg : signature) :
  extcall_properties_backward (inline_assembly_sem id sg) sg

@[rocq_alias builtin_or_external_sem]
def builtin_or_external_sem (name : String) (sg : signature) : extcall_sem :=
  match lookup_builtin_function name sg with
  | some bf => known_builtin_sem bf
  | none => external_functions_sem name sg

@[rocq_alias external_call]
def external_call (ef : external_function) : extcall_sem :=
  match ef with
  | EF_external name sg => external_functions_sem name sg
  | EF_builtin name sg => builtin_or_external_sem name sg
  | EF_runtime name sg => builtin_or_external_sem name sg
  | EF_vload chunk => volatile_load_sem chunk
  | EF_vstore chunk => volatile_store_sem chunk
  | EF_malloc => extcall_malloc_sem
  | EF_free => extcall_free_sem
  | EF_memcpy sz al => extcall_memcpy_sem sz al
  | EF_annot _ text targs => extcall_annot_sem text targs
  | EF_annot_val _ text targ => extcall_annot_val_sem text targ
  | EF_inline_asm text sg _ => inline_assembly_sem text sg
  | EF_debug .. => extcall_debug_sem
  | EF_capture => extcall_capture_sem

@[rocq_alias is_external_ef]
def is_external_ef : external_function → Prop
  | EF_external .. => True
  | EF_builtin name sg | EF_runtime name sg =>
      match lookup_builtin_function name sg with
      | some _ => False
      | none => True
  | EF_vload .. | EF_inline_asm .. | EF_capture => True
  | _ => False

@[rocq_alias is_external_efb]
def is_external_efb : external_function → Bool
  | EF_external .. => true
  | EF_builtin name sg | EF_runtime name sg =>
      match lookup_builtin_function name sg with
      | some _ => false
      | none => true
  | EF_vload .. | EF_inline_asm .. | EF_capture => true
  | _ => false

/-- Lean's proposition/Boolean equivalence form of Coq's `reflect`. -/
@[rocq_alias is_external_ef_reflect]
theorem is_external_ef_reflect (ef : external_function) :
    is_external_ef ef ↔ is_external_efb ef = true := by
  have TRUE_REFLECT : True ↔ true = true := by
    constructor
    · intro H
      rfl
    · intro H
      exact True.intro
  have FALSE_REFLECT : False ↔ false = true := by
    constructor
    · intro H
      exact False.elim H
    · intro H
      exact Bool.noConfusion H
  cases ef with
  | EF_external name sg => exact TRUE_REFLECT
  | EF_builtin name sg =>
      change (match lookup_builtin_function name sg with
        | some _ => False
        | none => True) ↔
        (match lookup_builtin_function name sg with
          | some _ => false
          | none => true) = true
      cases HLOOKUP : lookup_builtin_function name sg with
      | none =>
          exact TRUE_REFLECT
      | some bf =>
          exact FALSE_REFLECT
  | EF_runtime name sg =>
      change (match lookup_builtin_function name sg with
        | some _ => False
        | none => True) ↔
        (match lookup_builtin_function name sg with
          | some _ => false
          | none => true) = true
      cases HLOOKUP : lookup_builtin_function name sg with
      | none =>
          exact TRUE_REFLECT
      | some bf =>
          exact FALSE_REFLECT
  | EF_vload chunk => exact TRUE_REFLECT
  | EF_vstore chunk => exact FALSE_REFLECT
  | EF_malloc => exact FALSE_REFLECT
  | EF_free => exact FALSE_REFLECT
  | EF_memcpy sz al => exact FALSE_REFLECT
  | EF_annot kind text targs => exact FALSE_REFLECT
  | EF_annot_val kind text targ => exact FALSE_REFLECT
  | EF_inline_asm text sg clobbers => exact TRUE_REFLECT
  | EF_debug kind text targs => exact FALSE_REFLECT
  | EF_capture => exact TRUE_REFLECT

private theorem volatile_load_common (chunk : memory_chunk) :
    extcall_properties_common (volatile_load_sem chunk)
      (mkSignature [Tptr] (rettype_of_chunk chunk)) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL
    rename_i b ofs addr TOPTR LOAD
    cases LOAD with
    | volatile_load_vol _ _ v _ _ _ _ =>
        exact Val.load_result_rettype chunk v
    | volatile_load_nonvol v _ LOAD =>
        exact Mem.load_rettype m₁ chunk b (Ptrofs.unsigned ofs) vres LOAD
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    cases CALL
    rename_i b ofs addr TOPTR LOAD
    exact volatile_load_sem_intro b ofs m₁ t vres addr TOPTR
      (volatile_load_preserved ge₁ ge₂ chunk m₁ b ofs t vres EQUIV LOAD)
  · intro ge vargs m₁ t vres m₂ b CALL VALID
    cases CALL
    exact VALID
  · intro ge vargs m₁ t vres m₂ b ofs p CALL VALID PERM
    cases CALL
    exact PERM
  · intro ge vargs m₁ t vres m₂ b ofs n bytes CALL VALID LOAD READONLY
    cases CALL
    exact LOAD
  · intro ge vargs m₁ t vres m₂ CALL b caddr CONCRETE
    cases CALL
    exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b ofs NONEMPTY
    cases CALL
    exact NONEMPTY

private theorem volatile_store_common (chunk : memory_chunk) :
    extcall_properties_common (volatile_store_sem chunk)
      (mkSignature [Tptr, type_of_chunk chunk] rettype.Tvoid) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL
    rfl
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    cases CALL
    rename_i b ofs v addr TOPTR STORE
    exact volatile_store_sem_intro b ofs m₁ v t m₂ addr TOPTR
      (volatile_store_preserved ge₁ ge₂ chunk m₁ b ofs v t m₂ EQUIV STORE)
  · intro ge vargs m₁ t vres m₂ b CALL VALID
    cases CALL
    rename_i b₀ ofs v addr TOPTR STORE
    cases STORE with
    | volatile_store_vol => exact VALID
    | volatile_store_nonvol =>
        rename_i _ STORE
        unfold Mem.valid_block Plt at VALID ⊢
        rw [Mem.nextblock_store chunk m₁ b₀ (Ptrofs.unsigned ofs) v m₂ STORE]
        exact VALID
  · intro ge vargs m₁ t vres m₂ b ofs₀ p CALL VALID PERM
    cases CALL
    rename_i b₀ ofs v addr TOPTR STORE
    cases STORE with
    | volatile_store_vol => exact PERM
    | volatile_store_nonvol =>
        rename_i _ STORE
        exact Mem.perm_store_2 chunk m₁ b₀ (Ptrofs.unsigned ofs) v m₂ STORE
          b ofs₀ Max p PERM
  · intro ge vargs m₁ t vres m₂ b ofs n bytes CALL VALID LOAD READONLY
    cases CALL
    rename_i b₀ ofs₀ v addr TOPTR STORE
    exact unchanged_on_readonly m₁ m₂ b ofs n bytes
      (volatile_store_readonly ge chunk m₁ b₀ ofs₀ v t m₂ STORE)
      VALID LOAD READONLY
  · intro ge vargs m₁ t vres m₂ CALL b caddr CONCRETE
    cases CALL
    rename_i b₀ ofs v addr TOPTR STORE
    cases STORE with
    | volatile_store_vol => exact CONCRETE
    | volatile_store_nonvol =>
        rename_i _ STORE
        rw [← Mem.concrete_store chunk m₁ m₂ b₀ (Ptrofs.unsigned ofs) v STORE]
        exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b ofs₀ NONEMPTY
    cases CALL
    rename_i b₀ ofs v addr TOPTR STORE
    cases STORE with
    | volatile_store_vol => exact NONEMPTY
    | volatile_store_nonvol =>
        rename_i _ STORE
        rcases NONEMPTY with ⟨PERM, ONLY⟩
        constructor
        · exact Mem.perm_store_1 chunk m₁ b₀ (Ptrofs.unsigned ofs) v m₂ STORE
            b ofs₀ Max Nonempty PERM
        · intro k p HP
          apply ONLY k p
          exact Mem.perm_store_2 chunk m₁ b₀ (Ptrofs.unsigned ofs) v m₂ STORE
            b ofs₀ k p HP

private theorem extcall_annot_common (text : String) (targs : List typ) :
    extcall_properties_common (extcall_annot_sem text targs)
      (mkSignature targs rettype.Tvoid) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL
    rfl
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    rcases EQUIV with ⟨SYMBOLS, PUBLIC, VOLATILE⟩
    cases CALL
    rename_i args MATCH
    exact extcall_annot_sem_intro vargs m₁ args
      (eventval_list_match_preserved ge₁ ge₂ PUBLIC SYMBOLS
        args targs vargs MATCH)
  · intro ge vargs m₁ t vres m₂ b CALL VALID
    cases CALL
    exact VALID
  · intro ge vargs m₁ t vres m₂ b ofs p CALL VALID PERM
    cases CALL
    exact PERM
  · intro ge vargs m₁ t vres m₂ b ofs n bytes CALL VALID LOAD READONLY
    cases CALL
    exact LOAD
  · intro ge vargs m₁ t vres m₂ CALL b caddr CONCRETE
    cases CALL
    exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b ofs NONEMPTY
    cases CALL
    exact NONEMPTY

private theorem extcall_annot_val_common (text : String) (targ : typ) :
    extcall_properties_common (extcall_annot_val_sem text targ)
      (mkSignature [targ] (rettype.Tret targ)) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL
    rename_i arg MATCH
    exact eventval_match_type ge arg targ vres MATCH
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    rcases EQUIV with ⟨SYMBOLS, PUBLIC, VOLATILE⟩
    cases CALL
    rename_i arg MATCH
    exact extcall_annot_val_sem_intro vres m₁ arg
      (eventval_match_preserved ge₁ ge₂ PUBLIC SYMBOLS arg targ vres MATCH)
  · intro ge vargs m₁ t vres m₂ b CALL VALID
    cases CALL
    exact VALID
  · intro ge vargs m₁ t vres m₂ b ofs p CALL VALID PERM
    cases CALL
    exact PERM
  · intro ge vargs m₁ t vres m₂ b ofs n bytes CALL VALID LOAD READONLY
    cases CALL
    exact LOAD
  · intro ge vargs m₁ t vres m₂ CALL b caddr CONCRETE
    cases CALL
    exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b ofs NONEMPTY
    cases CALL
    exact NONEMPTY

private theorem extcall_debug_common (targs : List typ) :
    extcall_properties_common extcall_debug_sem
      (mkSignature targs rettype.Tvoid) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL
    rfl
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    cases CALL
    exact extcall_debug_sem_intro vargs m₁
  · intro ge vargs m₁ t vres m₂ b CALL VALID
    cases CALL
    exact VALID
  · intro ge vargs m₁ t vres m₂ b ofs p CALL VALID PERM
    cases CALL
    exact PERM
  · intro ge vargs m₁ t vres m₂ b ofs n bytes CALL VALID LOAD READONLY
    cases CALL
    exact LOAD
  · intro ge vargs m₁ t vres m₂ CALL b caddr CONCRETE
    cases CALL
    exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b ofs NONEMPTY
    cases CALL
    exact NONEMPTY

private theorem known_builtin_common (bf : builtin_function) :
    extcall_properties_common (known_builtin_sem bf)
      (builtin_function_sig bf) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL
    rename_i SEM
    have TYPE := builtin_function_sem_well_typed bf vargs
    unfold val_opt_has_rettype at TYPE
    rw [SEM] at TYPE
    exact TYPE
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    cases CALL
    rename_i SEM
    exact known_builtin_sem_intro vargs vres m₁ SEM
  · intro ge vargs m₁ t vres m₂ b CALL VALID
    cases CALL
    exact VALID
  · intro ge vargs m₁ t vres m₂ b ofs p CALL VALID PERM
    cases CALL
    exact PERM
  · intro ge vargs m₁ t vres m₂ b ofs n bytes CALL VALID LOAD READONLY
    cases CALL
    exact LOAD
  · intro ge vargs m₁ t vres m₂ CALL b caddr CONCRETE
    cases CALL
    exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b ofs NONEMPTY
    cases CALL
    exact NONEMPTY

private theorem extcall_malloc_unchanged
    (P : block → _root_.Int → Prop)
    (m m' : mem) (b : block) (m'' : mem) (sz : ptrofs)
    (ALLOC : Mem.alloc m (-size_chunk Mptr) (Ptrofs.unsigned sz) = (m', b))
    (STORE : Mem.store Mptr m' b (-size_chunk Mptr) (Vptrofs sz) = some m'') :
    Mem.unchanged_on P m m'' := by
  have FRESH : ¬Mem.valid_block m b :=
    Mem.fresh_block_alloc m (-size_chunk Mptr) (Ptrofs.unsigned sz) m' b ALLOC
  have UALLOC := Mem.alloc_unchanged_on
    (fun b₁ _ => b₁ ≠ b) m (-size_chunk Mptr) (Ptrofs.unsigned sz) m' b ALLOC
  have USTORE : Mem.unchanged_on (fun b₁ _ => b₁ ≠ b) m' m'' := by
    apply Mem.store_unchanged_on
      (fun b₁ _ => b₁ ≠ b) Mptr m' b (-size_chunk Mptr) (Vptrofs sz) m'' STORE
    intro i HLO HHI HNE
    exact HNE rfl
  apply Mem.unchanged_on_implies (fun b₁ _ => b₁ ≠ b) P m m''
    (Mem.unchanged_on_trans (fun b₁ _ => b₁ ≠ b) m m' m'' UALLOC USTORE)
  intro b₁ ofs HP VALID
  exact Mem.valid_not_valid_diff m b₁ b VALID FRESH

private theorem extcall_malloc_common :
    extcall_properties_common extcall_malloc_sem
      (mkSignature [Tptr] (rettype.Tret Tptr)) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL
    unfold Tptr
    cases HARCH : Archi.ptr64 <;>
      simp only [HARCH, mkSignature, Val.has_rettype, Val.has_type,
        Bool.false_eq_true, ↓reduceIte]
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    cases CALL
    rename_i sz m' b ALLOC STORE
    exact extcall_malloc_sem_intro sz m₁ m' b m₂ ALLOC STORE
  · intro ge vargs m₁ t vres m₂ b₀ CALL VALID
    cases CALL
    rename_i sz m' b ALLOC STORE
    have VALID' := Mem.valid_block_alloc m₁ (-size_chunk Mptr)
      (Ptrofs.unsigned sz) m' b ALLOC b₀ VALID
    unfold Mem.valid_block Plt at VALID' ⊢
    rw [Mem.nextblock_store Mptr m' b (-size_chunk Mptr) (Vptrofs sz) m₂ STORE]
    exact VALID'
  · intro ge vargs m₁ t vres m₂ b₀ ofs p CALL VALID PERM
    cases CALL
    rename_i sz m' b ALLOC STORE
    have PERM' := Mem.perm_store_2 Mptr m' b (-size_chunk Mptr)
      (Vptrofs sz) m₂ STORE b₀ ofs Max p PERM
    apply Mem.perm_alloc_4 m₁ (-size_chunk Mptr) (Ptrofs.unsigned sz)
      m' b ALLOC b₀ ofs Max p PERM'
    exact Mem.valid_not_valid_diff m₁ b₀ b VALID
      (Mem.fresh_block_alloc m₁ (-size_chunk Mptr)
        (Ptrofs.unsigned sz) m' b ALLOC)
  · intro ge vargs m₁ t vres m₂ b₀ ofs n bytes CALL VALID LOAD READONLY
    cases CALL
    rename_i sz m' b ALLOC STORE
    exact unchanged_on_readonly m₁ m₂ b₀ ofs n bytes
      (extcall_malloc_unchanged (loc_not_writable m₁)
        m₁ m' b m₂ sz ALLOC STORE)
      VALID LOAD READONLY
  · intro ge vargs m₁ t vres m₂ CALL b₀ caddr CONCRETE
    cases CALL
    rename_i sz m' b ALLOC STORE
    rw [← Mem.concrete_store Mptr m' m₂ b (-size_chunk Mptr) (Vptrofs sz) STORE]
    rw [← Mem.concrete_alloc m₁ (-size_chunk Mptr) (Ptrofs.unsigned sz) m' b ALLOC]
    exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b₀ ofs NONEMPTY
    cases CALL
    rename_i sz m' b ALLOC STORE
    rcases NONEMPTY with ⟨PERM, ONLY⟩
    have PERM_ALLOC := Mem.perm_alloc_1 m₁ (-size_chunk Mptr)
      (Ptrofs.unsigned sz) m' b ALLOC b₀ ofs Max Nonempty PERM
    constructor
    · exact Mem.perm_store_1 Mptr m' b (-size_chunk Mptr)
        (Vptrofs sz) m₂ STORE b₀ ofs Max Nonempty PERM_ALLOC
    · intro k p HP
      apply ONLY k p
      have HP' := Mem.perm_store_2 Mptr m' b (-size_chunk Mptr)
        (Vptrofs sz) m₂ STORE b₀ ofs k p HP
      apply Mem.perm_alloc_4 m₁ (-size_chunk Mptr) (Ptrofs.unsigned sz)
        m' b ALLOC b₀ ofs k p HP'
      exact Mem.valid_not_valid_diff m₁ b₀ b
        (Mem.perm_valid_block m₁ b₀ ofs Max Nonempty PERM)
        (Mem.fresh_block_alloc m₁ (-size_chunk Mptr)
          (Ptrofs.unsigned sz) m' b ALLOC)

private theorem extcall_free_common :
    extcall_properties_common extcall_free_sem
      (mkSignature [Tptr] rettype.Tvoid) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL <;> rfl
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    cases CALL with
    | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOAD POSITIVE FREE =>
        exact extcall_free_sem_ptr b lo sz m₁ m₂ addr TOPTR LOAD POSITIVE FREE
    | extcall_free_sem_null m =>
        exact extcall_free_sem_null m₁
  · intro ge vargs m₁ t vres m₂ b₀ CALL VALID
    cases CALL with
    | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOAD POSITIVE FREE =>
        exact Mem.valid_block_free_1 m₁ b
          (Ptrofs.unsigned lo - size_chunk Mptr)
          (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m₂ FREE b₀ VALID
    | extcall_free_sem_null => exact VALID
  · intro ge vargs m₁ t vres m₂ b₀ ofs p CALL VALID PERM
    cases CALL with
    | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOAD POSITIVE FREE =>
        exact Mem.perm_free_3 m₁ b
          (Ptrofs.unsigned lo - size_chunk Mptr)
          (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m₂ FREE
          b₀ ofs Max p PERM
    | extcall_free_sem_null => exact PERM
  · intro ge vargs m₁ t vres m₂ b₀ ofs n bytes CALL VALID LOAD READONLY
    cases CALL with
    | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOADPTR POSITIVE FREE =>
        apply unchanged_on_readonly m₁ m₂ b₀ ofs n bytes
        · apply Mem.free_unchanged_on (loc_not_writable m₁) m₁ b
            (Ptrofs.unsigned lo - size_chunk Mptr)
            (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m₂ FREE
          intro i HLO HHI HNOTWRITABLE
          apply HNOTWRITABLE
          apply Mem.perm_cur_max
          apply Mem.perm_implies m₁ b i Cur Freeable Writable
          · exact Mem.free_range_perm m₁ b
              (Ptrofs.unsigned lo - size_chunk Mptr)
              (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m₂ FREE i HLO HHI
          · exact perm_F_any Writable
        · exact VALID
        · exact LOAD
        · exact READONLY
    | extcall_free_sem_null => exact LOAD
  · intro ge vargs m₁ t vres m₂ CALL b₀ caddr CONCRETE
    cases CALL with
    | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOAD POSITIVE FREE =>
        rw [← Mem.concrete_free m₁ b
          (Ptrofs.unsigned lo - size_chunk Mptr)
          (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m₂ FREE]
        exact CONCRETE
    | extcall_free_sem_null => exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b₀ ofs NONEMPTY
    cases CALL with
    | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOAD POSITIVE FREE =>
        rcases NONEMPTY with ⟨PERM, ONLY⟩
        have OUT : b₀ ≠ b ∨
            ofs < Ptrofs.unsigned lo - size_chunk Mptr ∨
            Ptrofs.unsigned lo + Ptrofs.unsigned sz ≤ ofs := by
          by_cases HB : b₀ = b
          · subst b₀
            by_cases HLO : ofs < Ptrofs.unsigned lo - size_chunk Mptr
            · exact Or.inr (Or.inl HLO)
            · by_cases HHI : Ptrofs.unsigned lo + Ptrofs.unsigned sz ≤ ofs
              · exact Or.inr (Or.inr HHI)
              · have FREEABLE := Mem.free_range_perm m₁ b
                  (Ptrofs.unsigned lo - size_chunk Mptr)
                  (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m₂ FREE
                  ofs (by omega) (by omega)
                have EQ := ONLY Cur Freeable FREEABLE
                contradiction
          · exact Or.inl HB
        constructor
        · exact Mem.perm_free_1 m₁ b
            (Ptrofs.unsigned lo - size_chunk Mptr)
            (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m₂ FREE
            b₀ ofs Max Nonempty OUT PERM
        · intro k p HP
          apply ONLY k p
          exact Mem.perm_free_3 m₁ b
            (Ptrofs.unsigned lo - size_chunk Mptr)
            (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m₂ FREE
            b₀ ofs k p HP
    | extcall_free_sem_null => exact NONEMPTY

private theorem extcall_memcpy_common (sz al : _root_.Int) :
    extcall_properties_common (extcall_memcpy_sem sz al)
      (mkSignature [Tptr, Tptr] rettype.Tvoid) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL <;> rfl
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    cases CALL with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' addr addr'
        SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
        DISJOINT LOAD STORE =>
        exact extcall_memcpy_sem_intro bdst odst bsrc osrc m₁ bytes m₂
          addr addr' SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED
          SRC_ALIGNED DST_ALIGNED DISJOINT LOAD STORE
    | extcall_memcpy_sem_zero m addr addr' SZ =>
        exact extcall_memcpy_sem_zero m₁ addr addr' SZ
  · intro ge vargs m₁ t vres m₂ b CALL VALID
    cases CALL with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' addr addr'
        SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
        DISJOINT LOAD STORE =>
        exact Mem.storebytes_valid_block_1 m₁ bdst (Ptrofs.unsigned odst)
          bytes m₂ STORE b VALID
    | extcall_memcpy_sem_zero => exact VALID
  · intro ge vargs m₁ t vres m₂ b ofs p CALL VALID PERM
    cases CALL with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' addr addr'
        SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
        DISJOINT LOAD STORE =>
        exact Mem.perm_storebytes_2 m₁ bdst (Ptrofs.unsigned odst)
          bytes m₂ STORE b ofs Max p PERM
    | extcall_memcpy_sem_zero => exact PERM
  · intro ge vargs m₁ t vres m₂ b ofs n bytes CALL VALID LOAD' READONLY
    cases CALL with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m copied m' addr addr'
        SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
        DISJOINT LOAD STORE =>
        apply unchanged_on_readonly m₁ m₂ b ofs n bytes
        · apply Mem.storebytes_unchanged_on (loc_not_writable m₁)
            m₁ bdst (Ptrofs.unsigned odst) copied m₂ STORE
          intro i HLO HHI HNOTWRITABLE
          apply HNOTWRITABLE
          apply Mem.perm_cur_max
          exact Mem.storebytes_range_perm m₁ bdst (Ptrofs.unsigned odst)
            copied m₂ STORE i HLO HHI
        · exact VALID
        · exact LOAD'
        · exact READONLY
    | extcall_memcpy_sem_zero => exact LOAD'
  · intro ge vargs m₁ t vres m₂ CALL b caddr CONCRETE
    cases CALL with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' addr addr'
        SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
        DISJOINT LOAD STORE =>
        rw [← Mem.concrete_storebytes m₁ bdst (Ptrofs.unsigned odst)
          bytes m₂ STORE]
        exact CONCRETE
    | extcall_memcpy_sem_zero => exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b ofs NONEMPTY
    cases CALL with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' addr addr'
        SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
        DISJOINT LOAD STORE =>
        rcases NONEMPTY with ⟨PERM, ONLY⟩
        constructor
        · exact Mem.perm_storebytes_1 m₁ bdst (Ptrofs.unsigned odst)
            bytes m₂ STORE b ofs Max Nonempty PERM
        · intro k p HP
          apply ONLY k p
          exact Mem.perm_storebytes_2 m₁ bdst (Ptrofs.unsigned odst)
            bytes m₂ STORE b ofs k p HP
    | extcall_memcpy_sem_zero => exact NONEMPTY

private theorem extcall_capture_common :
    extcall_properties_common extcall_capture_sem
      (mkSignature [Tptr] (if Archi.ptr64 then Tlong else Tint)) := by
  refine {
    ec_well_typed := ?_
    ec_symbols_preserved := ?_
    ec_valid_block := ?_
    ec_max_perm := ?_
    ec_readonly := ?_
    ec_binds := ?_
    ec_nonempty := ?_
  }
  · intro ge vargs m₁ t vres m₂ CALL
    cases CALL with
    | extcall_capture_sem_intro b m m' addr ofs v CAPTURE RET =>
        subst vres
        cases HARCH : Archi.ptr64 <;>
          simp only [mkSignature, Bool.false_eq_true, ↓reduceIte,
            Val.has_rettype, Val.has_type]
    | extcall_capture_sem_fail =>
        cases HARCH : Archi.ptr64 <;>
          simp only [mkSignature, Bool.false_eq_true, ↓reduceIte,
            Val.has_rettype, Val.has_type]
    | extcall_capture_int PTRSZ =>
        simp only [PTRSZ, mkSignature, Bool.false_eq_true, ↓reduceIte,
          Val.has_rettype, Val.has_type]
    | extcall_capture_long PTRSZ =>
        simp only [PTRSZ, mkSignature, ↓reduceIte,
          Val.has_rettype, Val.has_type]
  · intro ge₁ ge₂ vargs m₁ t vres m₂ EQUIV CALL
    cases CALL with
    | extcall_capture_sem_intro b m m' addr ofs v CAPTURE RET =>
        exact extcall_capture_sem_intro b m₁ m₂ addr ofs vres CAPTURE RET
    | extcall_capture_sem_fail b m ofs OOM =>
        exact extcall_capture_sem_fail b m₁ ofs OOM
    | extcall_capture_int PTRSZ m n =>
        exact extcall_capture_int PTRSZ m₁ n
    | extcall_capture_long PTRSZ m n =>
        exact extcall_capture_long PTRSZ m₁ n
  · intro ge vargs m₁ t vres m₂ b₀ CALL VALID
    cases CALL with
    | extcall_capture_sem_intro b m m' addr ofs v CAPTURE RET =>
        unfold Mem.valid_block Plt at VALID ⊢
        rw [Mem.nextblock_capture CAPTURE]
        exact VALID
    | extcall_capture_sem_fail => exact VALID
    | extcall_capture_int => exact VALID
    | extcall_capture_long => exact VALID
  · intro ge vargs m₁ t vres m₂ b₀ ofs p CALL VALID PERM
    cases CALL with
    | extcall_capture_sem_intro b m m' addr ofs' v CAPTURE RET =>
        have UNCHANGED := Mem.capture_unchanged_on (fun _ _ => True)
          m₁ b addr m₂ CAPTURE
        exact (UNCHANGED.unchanged_on_perm b₀ ofs Max p trivial VALID).mpr PERM
    | extcall_capture_sem_fail => exact PERM
    | extcall_capture_int => exact PERM
    | extcall_capture_long => exact PERM
  · intro ge vargs m₁ t vres m₂ b₀ ofs n bytes CALL VALID LOAD READONLY
    cases CALL with
    | extcall_capture_sem_intro b m m' addr ofs' v CAPTURE RET =>
        exact unchanged_on_readonly m₁ m₂ b₀ ofs n bytes
          (Mem.capture_unchanged_on (loc_not_writable m₁)
            m₁ b addr m₂ CAPTURE)
          VALID LOAD READONLY
    | extcall_capture_sem_fail => exact LOAD
    | extcall_capture_int => exact LOAD
    | extcall_capture_long => exact LOAD
  · intro ge vargs m₁ t vres m₂ CALL b₀ caddr CONCRETE
    cases CALL with
    | extcall_capture_sem_intro b m m' addr ofs v CAPTURE RET =>
        exact (Mem.capture_unchanged_on (fun _ _ => True)
          m₁ b addr m₂ CAPTURE).unchanged_concrete b₀ caddr
          (Mem.concrete_valid m₁ b₀ caddr CONCRETE) CONCRETE
    | extcall_capture_sem_fail => exact CONCRETE
    | extcall_capture_int => exact CONCRETE
    | extcall_capture_long => exact CONCRETE
  · intro ge vargs m₁ t vres m₂ CALL b₀ ofs NONEMPTY
    cases CALL with
    | extcall_capture_sem_intro b m m' addr ofs' v CAPTURE RET =>
        rcases NONEMPTY with ⟨PERM, ONLY⟩
        have UNCHANGED := Mem.capture_unchanged_on (fun _ _ => True)
          m₁ b addr m₂ CAPTURE
        constructor
        · exact (UNCHANGED.unchanged_on_perm b₀ ofs Max Nonempty trivial
            (Mem.perm_valid_block m₁ b₀ ofs Max Nonempty PERM)).mp PERM
        · intro k p HP
          apply ONLY k p
          exact (UNCHANGED.unchanged_on_perm b₀ ofs k p trivial
            (Mem.perm_valid_block m₁ b₀ ofs Max Nonempty PERM)).mpr HP
    | extcall_capture_sem_fail => exact NONEMPTY
    | extcall_capture_int => exact NONEMPTY
    | extcall_capture_long => exact NONEMPTY

@[rocq_alias external_call_common_spec]
theorem external_call_common_spec (ef : external_function) :
    extcall_properties_common (external_call ef) (ef_sig ef) := by
  cases ef with
  | EF_external name sg =>
      exact (external_functions_properties name sg).ec_properties_backward_common
  | EF_builtin name sg =>
      change extcall_properties_common (builtin_or_external_sem name sg) sg
      unfold builtin_or_external_sem
      split
      · rename_i bf HLOOKUP
        rw [← lookup_builtin_function_sig name sg bf HLOOKUP]
        exact known_builtin_common bf
      · exact (external_functions_properties name sg).ec_properties_backward_common
  | EF_runtime name sg =>
      change extcall_properties_common (builtin_or_external_sem name sg) sg
      unfold builtin_or_external_sem
      split
      · rename_i bf HLOOKUP
        rw [← lookup_builtin_function_sig name sg bf HLOOKUP]
        exact known_builtin_common bf
      · exact (external_functions_properties name sg).ec_properties_backward_common
  | EF_vload chunk =>
      exact volatile_load_common chunk
  | EF_vstore chunk =>
      exact volatile_store_common chunk
  | EF_malloc =>
      exact extcall_malloc_common
  | EF_free =>
      exact extcall_free_common
  | EF_memcpy sz al =>
      exact extcall_memcpy_common sz al
  | EF_annot kind text targs =>
      exact extcall_annot_common text targs
  | EF_annot_val kind text targ =>
      exact extcall_annot_val_common text targ
  | EF_inline_asm text sg clobbers =>
      exact (inline_assembly_properties text sg).ec_properties_backward_common
  | EF_debug kind text targs =>
      exact extcall_debug_common targs
  | EF_capture =>
      exact extcall_capture_common

@[rocq_alias external_call_well_typed_gen]
def external_call_well_typed_gen (ef : external_function) :=
  (external_call_common_spec ef).ec_well_typed

@[rocq_alias external_call_symbols_preserved]
def external_call_symbols_preserved (ef : external_function) :=
  (external_call_common_spec ef).ec_symbols_preserved

@[rocq_alias external_call_valid_block]
def external_call_valid_block (ef : external_function) :=
  (external_call_common_spec ef).ec_valid_block

@[rocq_alias external_call_max_perm]
def external_call_max_perm (ef : external_function) :=
  (external_call_common_spec ef).ec_max_perm

@[rocq_alias external_call_readonly]
def external_call_readonly (ef : external_function) :=
  (external_call_common_spec ef).ec_readonly

@[rocq_alias external_call_well_typed]
theorem external_call_well_typed (ef : external_function)
    (ge : Senv.t) (vargs : List val) (m₁ : mem) (t : trace)
    (vres : val) (m₂ : mem)
    (CALL : external_call ef ge vargs m₁ t vres m₂) :
    Val.has_type vres (proj_sig_res (ef_sig ef)) := by
  apply Val.has_proj_rettype
  exact external_call_well_typed_gen ef ge vargs m₁ t vres m₂ CALL

@[rocq_alias external_call_nextblock]
theorem external_call_nextblock (ef : external_function) (ge : Senv.t)
    (vargs : List val) (m₁ : mem) (t : trace) (vres : val) (m₂ : mem)
    (CALL : external_call ef ge vargs m₁ t vres m₂) :
    Ple m₁.nextblock m₂.nextblock := by
  by_contra NOT_LE
  have LT : Plt m₂.nextblock m₁.nextblock := by
    unfold Ple at NOT_LE
    unfold Plt
    omega
  have VALID₁ : Mem.valid_block m₁ m₂.nextblock := LT
  have VALID₂ := external_call_valid_block ef ge vargs m₁ t vres m₂
    m₂.nextblock CALL VALID₁
  exact (Plt_strict m₂.nextblock) VALID₂

/-! Special case of memory injection used by the backward-compatible
CompCert simulation proofs. -/

@[rocq_alias meminj_preserves_globals]
def meminj_preserves_globals {F V : Type} (ge : Genv.t F V)
    (f : block → Option (block × _root_.Int)) : Prop :=
  (∀ id b, Genv.find_symbol ge id = some b → f b = some (b, 0)) ∧
  (∀ b gv, Genv.find_var_info ge b = some gv → f b = some (b, 0)) ∧
  (∀ b1 b2 delta gv, Genv.find_var_info ge b2 = some gv →
    f b1 = some (b2, delta) → b2 = b1)

@[rocq_alias meminj_preserves_globals_to_symbols_inject]
theorem meminj_preserves_globals_to_symbols_inject {F V : Type}
    (ge : Genv.t F V) (f : meminj)
    (GENV : meminj_preserves_globals ge f) :
    symbols_inject f (Genv.to_senv ge) (Genv.to_senv ge) := by
  rcases GENV with ⟨SYMBOLS, VARS, IMAGE⟩
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro id b1 b2 delta MAP FIND
    have SELF := SYMBOLS id b1 FIND
    rw [SELF] at MAP
    cases MAP
    exact ⟨rfl, FIND⟩
  · intro id b1 PUBLIC FIND
    exact ⟨b1, SYMBOLS id b1 FIND, FIND⟩
  · intro b1 b2 delta MAP
    change Genv.block_is_volatile ge b2 = Genv.block_is_volatile ge b1
    cases VAR1 : Genv.find_var_info ge b1 with
    | none =>
        cases VAR2 : Genv.find_var_info ge b2 with
        | none => simp [Genv.block_is_volatile, VAR1, VAR2]
        | some gv2 =>
            have SAME := IMAGE b1 b2 delta gv2 VAR2 MAP
            subst b2
            rw [VAR1] at VAR2
    | some gv1 =>
        have SELF := VARS b1 gv1 VAR1
        rw [SELF] at MAP
        cases MAP
        rfl

@[rocq_alias eval_builtin_arg]
inductive eval_builtin_arg {A : Type} (ge : Senv.t) (e : A → val)
    (sp : val) (m : mem) : builtin_arg A → val → Prop where
  | eval_BA (x : A) :
      eval_builtin_arg ge e sp m (BA x) (e x)
  | eval_BA_int (n : int) :
      eval_builtin_arg ge e sp m (BA_int n) (Vint n)
  | eval_BA_long (n : int64) :
      eval_builtin_arg ge e sp m (BA_long n) (Vlong n)
  | eval_BA_float (n : float) :
      eval_builtin_arg ge e sp m (BA_float n) (Vfloat n)
  | eval_BA_single (n : float32) :
      eval_builtin_arg ge e sp m (BA_single n) (Vsingle n)
  | eval_BA_loadstack (chunk : memory_chunk) (ofs : ptrofs) (v : val)
      (LOAD : Mem.loadv chunk m (Val.offset_ptr sp ofs) = some v) :
      eval_builtin_arg ge e sp m (BA_loadstack chunk ofs) v
  | eval_BA_addrstack (ofs : ptrofs) :
      eval_builtin_arg ge e sp m (BA_addrstack ofs) (Val.offset_ptr sp ofs)
  | eval_BA_loadglobal (chunk : memory_chunk) (id : ident) (ofs : ptrofs)
      (v : val)
      (LOAD : Mem.loadv chunk m (Senv.symbol_address ge id ofs) = some v) :
      eval_builtin_arg ge e sp m (BA_loadglobal chunk id ofs) v
  | eval_BA_addrglobal (id : ident) (ofs : ptrofs) :
      eval_builtin_arg ge e sp m (BA_addrglobal id ofs)
        (Senv.symbol_address ge id ofs)
  | eval_BA_splitlong (hi lo : builtin_arg A) (vhi vlo : val)
      (EVALHI : eval_builtin_arg ge e sp m hi vhi)
      (EVALLO : eval_builtin_arg ge e sp m lo vlo) :
      eval_builtin_arg ge e sp m (BA_splitlong hi lo)
        (Val.longofwords vhi vlo)
  | eval_BA_addptr (a1 a2 : builtin_arg A) (v1 v2 : val)
      (EVAL1 : eval_builtin_arg ge e sp m a1 v1)
      (EVAL2 : eval_builtin_arg ge e sp m a2 v2) :
      eval_builtin_arg ge e sp m (BA_addptr a1 a2)
        (if Archi.ptr64 then Val.addl v1 v2 else Val.add v1 v2)

export eval_builtin_arg
  (eval_BA eval_BA_int eval_BA_long eval_BA_float eval_BA_single
    eval_BA_loadstack eval_BA_addrstack eval_BA_loadglobal eval_BA_addrglobal
    eval_BA_splitlong eval_BA_addptr)

@[rocq_alias eval_builtin_args]
def eval_builtin_args {A : Type} (ge : Senv.t) (e : A → val)
    (sp : val) (m : mem) (al : List (builtin_arg A)) (vl : List val) : Prop :=
  List.Forall₂ (eval_builtin_arg ge e sp m) al vl

@[rocq_alias eval_builtin_arg_determ]
theorem eval_builtin_arg_determ {A : Type} (ge : Senv.t)
    (e : A → val) (sp : val) (m : mem)
    (a : builtin_arg A) (v : val)
    (EV : eval_builtin_arg ge e sp m a v)
    (v' : val) (EV' : eval_builtin_arg ge e sp m a v') : v' = v := by
  induction EV generalizing v' with
  | eval_BA x =>
      cases EV'
      rfl
  | eval_BA_int n =>
      cases EV'
      rfl
  | eval_BA_long n =>
      cases EV'
      rfl
  | eval_BA_float n =>
      cases EV'
      rfl
  | eval_BA_single n =>
      cases EV'
      rfl
  | eval_BA_loadstack chunk ofs v LOAD =>
      cases EV' with
      | eval_BA_loadstack _ _ v' LOAD' =>
          exact Option.some.inj (LOAD'.symm.trans LOAD)
  | eval_BA_addrstack ofs =>
      cases EV'
      rfl
  | eval_BA_loadglobal chunk id ofs v LOAD =>
      cases EV' with
      | eval_BA_loadglobal _ _ _ v' LOAD' =>
          exact Option.some.inj (LOAD'.symm.trans LOAD)
  | eval_BA_addrglobal id ofs =>
      cases EV'
      rfl
  | eval_BA_splitlong hi lo vhi vlo EVALHI EVALLO IHhi IHlo =>
      cases EV' with
      | eval_BA_splitlong _ _ vhi' vlo' EVALHI' EVALLO' =>
          have HHI : vhi' = vhi := IHhi vhi' EVALHI'
          have HLO : vlo' = vlo := IHlo vlo' EVALLO'
          rw [HHI, HLO]
  | eval_BA_addptr a1 a2 v1 v2 EVAL1 EVAL2 IH1 IH2 =>
      cases EV' with
      | eval_BA_addptr _ _ v1' v2' EVAL1' EVAL2' =>
          have H1 : v1' = v1 := IH1 v1' EVAL1'
          have H2 : v2' = v2 := IH2 v2' EVAL2'
          rw [H1, H2]

@[rocq_alias eval_builtin_args_determ]
theorem eval_builtin_args_determ {A : Type} (ge : Senv.t)
    (e : A → val) (sp : val) (m : mem)
    (al : List (builtin_arg A)) (vl : List val)
    (EV : eval_builtin_args ge e sp m al vl)
    (vl' : List val) (EV' : eval_builtin_args ge e sp m al vl') :
    vl' = vl := by
  induction EV generalizing vl' with
  | nil =>
      cases EV'
      rfl
  | cons HEAD TAIL IH =>
      cases EV' with
      | cons HEAD' TAIL' =>
          have HHEAD :=
            eval_builtin_arg_determ ge e sp m _ _ HEAD _ HEAD'
          have HTAIL := IH _ TAIL'
          rw [HHEAD, HTAIL]

@[rocq_alias eval_builtin_arg_preserved]
theorem eval_builtin_arg_preserved {A : Type}
    (ge1 ge2 : Senv.t) (e : A → val) (sp : val) (m : mem)
    (symbols_preserved : ∀ id,
      ge2.find_symbol id = ge1.find_symbol id)
    (a : builtin_arg A) (v : val)
    (EVAL : eval_builtin_arg ge1 e sp m a v) :
    eval_builtin_arg ge2 e sp m a v := by
  have EQ : ∀ id ofs,
      Senv.symbol_address ge2 id ofs =
        Senv.symbol_address ge1 id ofs := by
    intro id ofs
    unfold Senv.symbol_address
    rw [symbols_preserved id]
  induction EVAL with
  | eval_BA x => exact eval_BA x
  | eval_BA_int n => exact eval_BA_int n
  | eval_BA_long n => exact eval_BA_long n
  | eval_BA_float n => exact eval_BA_float n
  | eval_BA_single n => exact eval_BA_single n
  | eval_BA_loadstack chunk ofs v LOAD =>
      exact eval_BA_loadstack chunk ofs v LOAD
  | eval_BA_addrstack ofs => exact eval_BA_addrstack ofs
  | eval_BA_loadglobal chunk id ofs v LOAD =>
      apply eval_BA_loadglobal chunk id ofs v
      rw [EQ id ofs]
      exact LOAD
  | eval_BA_addrglobal id ofs =>
      rw [← EQ id ofs]
      exact eval_BA_addrglobal id ofs
  | eval_BA_splitlong hi lo vhi vlo EVALHI EVALLO IHhi IHlo =>
      exact eval_BA_splitlong hi lo vhi vlo IHhi IHlo
  | eval_BA_addptr a1 a2 v1 v2 EVAL1 EVAL2 IH1 IH2 =>
      exact eval_BA_addptr a1 a2 v1 v2 IH1 IH2

@[rocq_alias eval_builtin_args_preserved]
theorem eval_builtin_args_preserved {A : Type}
    (ge1 ge2 : Senv.t) (e : A → val) (sp : val) (m : mem)
    (symbols_preserved : ∀ id,
      ge2.find_symbol id = ge1.find_symbol id)
    (al : List (builtin_arg A)) (vl : List val)
    (EVAL : eval_builtin_args ge1 e sp m al vl) :
    eval_builtin_args ge2 e sp m al vl := by
  induction EVAL with
  | nil => exact .nil
  | cons HEAD TAIL IH =>
      exact .cons
        (eval_builtin_arg_preserved ge1 ge2 e sp m
          symbols_preserved _ _ HEAD)
        IH

@[rocq_alias eval_builtin_arg_lessdef]
theorem eval_builtin_arg_lessdef {A : Type} (ge : Senv.t)
    (e1 e2 : A → val) (sp : val) (m1 m2 : mem)
    (env_lessdef : ∀ x, Val.lessdef (e1 x) (e2 x))
    (mem_extends : Mem.extends m1 m2) (a : builtin_arg A) (v1 : val)
    (EVAL : eval_builtin_arg ge e1 sp m1 a v1) :
    ∃ v2, eval_builtin_arg ge e2 sp m2 a v2 ∧ Val.lessdef v1 v2 := by
  induction EVAL with
  | eval_BA x =>
      exact ⟨e2 x, eval_BA x, env_lessdef x⟩
  | eval_BA_int n =>
      exact ⟨Vint n, eval_BA_int n, Val.lessdef_refl _⟩
  | eval_BA_long n =>
      exact ⟨Vlong n, eval_BA_long n, Val.lessdef_refl _⟩
  | eval_BA_float n =>
      exact ⟨Vfloat n, eval_BA_float n, Val.lessdef_refl _⟩
  | eval_BA_single n =>
      exact ⟨Vsingle n, eval_BA_single n, Val.lessdef_refl _⟩
  | eval_BA_loadstack chunk ofs v LOAD =>
      rcases Mem.loadv_extends chunk m1 m2 (Val.offset_ptr sp ofs)
          (Val.offset_ptr sp ofs) v mem_extends LOAD (Val.lessdef_refl _) with
        ⟨v', LOAD', LESS⟩
      exact ⟨v', eval_BA_loadstack chunk ofs v' LOAD', LESS⟩
  | eval_BA_addrstack ofs =>
      exact ⟨Val.offset_ptr sp ofs, eval_BA_addrstack ofs,
        Val.lessdef_refl _⟩
  | eval_BA_loadglobal chunk id ofs v LOAD =>
      rcases Mem.loadv_extends chunk m1 m2 (Senv.symbol_address ge id ofs)
          (Senv.symbol_address ge id ofs) v mem_extends LOAD
          (Val.lessdef_refl _) with
        ⟨v', LOAD', LESS⟩
      exact ⟨v', eval_BA_loadglobal chunk id ofs v' LOAD', LESS⟩
  | eval_BA_addrglobal id ofs =>
      exact ⟨Senv.symbol_address ge id ofs, eval_BA_addrglobal id ofs,
        Val.lessdef_refl _⟩
  | eval_BA_splitlong hi lo vhi vlo EVALHI EVALLO IHhi IHlo =>
      rcases IHhi with ⟨vhi', EVALHI', LESSHI⟩
      rcases IHlo with ⟨vlo', EVALLO', LESSLO⟩
      exact ⟨Val.longofwords vhi' vlo',
        eval_BA_splitlong hi lo vhi' vlo' EVALHI' EVALLO',
        Val.longofwords_lessdef vhi vlo vhi' vlo' LESSHI LESSLO⟩
  | eval_BA_addptr a1 a2 v1 v2 EVAL1 EVAL2 IH1 IH2 =>
      rcases IH1 with ⟨v1', EVAL1', LESS1⟩
      rcases IH2 with ⟨v2', EVAL2', LESS2⟩
      refine ⟨if Archi.ptr64 then Val.addl v1' v2' else Val.add v1' v2',
        eval_BA_addptr a1 a2 v1' v2' EVAL1' EVAL2', ?_⟩
      cases H : Archi.ptr64
      · simp only [Bool.false_eq_true, if_false]
        exact Val.add_lessdef v1 v1' v2 v2' LESS1 LESS2
      · simp only [if_true]
        exact Val.addl_lessdef v1 v1' v2 v2' LESS1 LESS2

@[rocq_alias eval_builtin_args_lessdef]
theorem eval_builtin_args_lessdef {A : Type} (ge : Senv.t)
    (e1 e2 : A → val) (sp : val) (m1 m2 : mem)
    (env_lessdef : ∀ x, Val.lessdef (e1 x) (e2 x))
    (mem_extends : Mem.extends m1 m2) (al : List (builtin_arg A))
    (vl1 : List val) (EVAL : eval_builtin_args ge e1 sp m1 al vl1) :
    ∃ vl2,
      eval_builtin_args ge e2 sp m2 al vl2 ∧ Val.lessdef_list vl1 vl2 := by
  induction EVAL with
  | nil =>
      exact ⟨[], List.Forall₂.nil, Val.lessdef_list_nil⟩
  | cons HEAD TAIL IH =>
      rcases eval_builtin_arg_lessdef ge e1 e2 sp m1 m2 env_lessdef
          mem_extends _ _ HEAD with ⟨v1', HEAD', LESSHEAD⟩
      rcases IH with ⟨vl', TAIL', LESSTAIL⟩
      exact ⟨v1' :: vl', List.Forall₂.cons HEAD' TAIL',
        Val.lessdef_list_cons _ _ _ _ LESSHEAD LESSTAIL⟩

@[rocq_alias ge_binded_store]
theorem ge_binded_store (ge : Senv.t) (m : mem)
    (gm : ident → Option Int) (chunk : memory_chunk) (b : block)
    (ofs : Int) (v : val) (m' : mem)
    (BIND : ge_binded ge m gm)
    (STORE : Mem.store chunk m b ofs v = some m') :
    ge_binded ge m' gm := by
  intro id PUBLIC b' FIND
  rcases BIND id PUBLIC b' FIND with ⟨CONCRETE, EXISTS⟩
  constructor
  · rw [← Mem.concrete_store chunk m m' b ofs v STORE]
    exact CONCRETE
  · exact EXISTS

@[rocq_alias ge_binded_alloc]
theorem ge_binded_alloc (ge : Senv.t) (m : mem)
    (gm : ident → Option Int) (lo hi : Int) (m' : mem) (v : block)
    (BIND : ge_binded ge m gm)
    (ALLOC : Mem.alloc m lo hi = (m', v)) :
    ge_binded ge m' gm := by
  intro id PUBLIC b FIND
  rcases BIND id PUBLIC b FIND with ⟨CONCRETE, EXISTS⟩
  constructor
  · rw [← Mem.concrete_alloc m lo hi m' v ALLOC]
    exact CONCRETE
  · exact EXISTS

@[rocq_alias ge_binded_free]
theorem ge_binded_free (ge : Senv.t) (m : mem)
    (gm : ident → Option Int) (v : block) (lo hi : Int) (m' : mem)
    (BIND : ge_binded ge m gm)
    (FREE : Mem.free m v lo hi = some m') :
    ge_binded ge m' gm := by
  intro id PUBLIC b FIND
  rcases BIND id PUBLIC b FIND with ⟨CONCRETE, EXISTS⟩
  constructor
  · rw [← Mem.concrete_free m v lo hi m' FREE]
    exact CONCRETE
  · exact EXISTS

@[rocq_alias ge_binded_external_call]
theorem ge_binded_external_call (ge : Senv.t) (m : mem)
    (gm : ident → Option Int) (ef : external_function) (vargs : List val)
    (t : trace) (vres : val) (m' : mem)
    (BIND : ge_binded ge m gm)
    (EXT : external_call ef ge vargs m t vres m') :
    ge_binded ge m' gm := by
  intro id PUBLIC b FIND
  rcases BIND id PUBLIC b FIND with ⟨CONCRETE, addr, ADDRESS⟩
  constructor
  · have OLD : PTree.get b m.mem_concrete = some addr :=
      CONCRETE.trans ADDRESS
    have NEW := (external_call_common_spec ef).ec_binds
      ge vargs m t vres m' EXT b addr OLD
    exact NEW.trans ADDRESS.symm
  · exact ⟨addr, ADDRESS⟩

@[rocq_alias forwrard_axiom_implies_backward_axiom]
theorem forwrard_axiom_implies_backward_axiom
    (sem : extcall_sem) (sg : signature)
    (FORWARD : extcall_properties sem sg) :
    extcall_properties_backward sem sg := by
  refine {
    ec_properties_backward_common := FORWARD.ec_properties_common
    ec_mem_extends_backward := ?_
    ec_mem_extends_backward_progress := ?_
    ec_mem_inject_backward := ?_
    ec_mem_inject_backward_progress := ?_
    ec_sound := ?_
    ec_concrete_extends_backward := ?_
    ec_concrete_extends_backward_progress := ?_
  }
  · intro ge vargs m1 t vres' m2' m1' vargs' CALLTGT MEXT VARGS
    by_cases EXISTS : ∃ t' vres m2, sem ge vargs m1 t' vres m2
    · rcases EXISTS with ⟨t', vres, m2, CALLSRC⟩
      rcases FORWARD.ec_mem_extends ge vargs m1 t' vres m2 m1' vargs'
          CALLSRC MEXT VARGS with
        ⟨vres'', m2'', CALLTGT', VRES, MEXT', UNCHANGED⟩
      rcases FORWARD.ec_determ ge vargs' m1' t' vres'' m2''
          t vres' m2' CALLTGT' CALLTGT with ⟨HTR, HVRES, HMEM⟩
      subst t'
      subst vres''
      subst m2''
      exact Or.inl ⟨vres, m2, CALLSRC, VRES, MEXT', UNCHANGED⟩
    · exact Or.inr (Or.inl (by
        intro t' vres m2 CALL
        exact EXISTS ⟨t', vres, m2, CALL⟩))
  · intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT VARGS
    rcases FORWARD.ec_mem_extends ge vargs m1 t vres m2 m1' vargs'
        CALL MEXT VARGS with ⟨vres', m2', CALL', _⟩
    exact ⟨t, vres', m2', CALL'⟩
  · intro ge1 ge2 vargs m1 t vres' m2' f m1' vargs'
      SYMBOLS CALLTGT MINJ VARGS
    by_cases EXISTS : ∃ t' vres m2, sem ge1 vargs m1 t' vres m2
    · rcases EXISTS with ⟨t', vres, m2, CALLSRC⟩
      rcases FORWARD.ec_mem_inject ge1 ge2 vargs m1 t' vres m2 f m1' vargs'
          SYMBOLS CALLSRC MINJ VARGS with
        ⟨f', vres'', m2'', CALLTGT', VRES, MINJ', UNMAPPED,
          OUTREACH, INCR, SEPARATED⟩
      rcases FORWARD.ec_determ ge2 vargs' m1' t' vres'' m2''
          t vres' m2' CALLTGT' CALLTGT with ⟨HTR, HVRES, HMEM⟩
      subst t'
      subst vres''
      subst m2''
      exact Or.inl ⟨f', vres, m2, CALLSRC, VRES, MINJ', UNMAPPED,
        OUTREACH, INCR, SEPARATED⟩
    · exact Or.inr (Or.inl (by
        intro t' vres m2 CALL
        exact EXISTS ⟨t', vres, m2, CALL⟩))
  · intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
      SYMBOLS CALL MINJ VARGS
    rcases FORWARD.ec_mem_inject ge1 ge2 vargs m1 t vres m2 f m1' vargs'
        SYMBOLS CALL MINJ VARGS with ⟨f', vres', m2', CALL', _⟩
    exact ⟨t, vres', m2', CALL'⟩
  · intro ge vargs m1 m2 t vres f SELF SYMBOLS CALLSRC MINJ VARGS
    rcases FORWARD.ec_mem_inject ge ge vargs m1 t vres m2 f m1 vargs
        SYMBOLS CALLSRC MINJ VARGS with
      ⟨f', vres', m2', CALL', VRES, MINJ', UNMAPPED,
        OUTREACH, INCR, SEPARATED⟩
    rcases FORWARD.ec_determ ge vargs m1 t vres m2
        t vres' m2' CALLSRC CALL' with ⟨_, HVRES, HMEM⟩
    subst vres'
    subst m2'
    exact ⟨f', VRES, MINJ', UNMAPPED, OUTREACH, INCR, SEPARATED⟩
  · intro ge vargs m1 t' vres' m2' m1' vargs' gm
      GEBIND CALLTGT CEXT VARGS
    by_cases EXISTS : ∃ t vres m2, sem ge vargs m1 t vres m2
    · rcases EXISTS with ⟨t, vres, m2, CALLSRC⟩
      rcases FORWARD.ec_mem_concrete_extends ge vargs m1 t vres m2
          m1' vargs' gm GEBIND CALLSRC CEXT VARGS with
        ⟨t'', vres'', m2'', TREL, CALLTGT', VRES, CEXT', UNCHANGED⟩
      rcases FORWARD.ec_determ ge vargs' m1' t'' vres'' m2''
          t' vres' m2' CALLTGT' CALLTGT with ⟨HTR, HVRES, HMEM⟩
      subst t''
      subst vres''
      subst m2''
      exact Or.inl ⟨t, vres, m2, TREL, CALLSRC, VRES, CEXT', UNCHANGED⟩
    · exact Or.inr (Or.inl (by
        intro t vres m2 CALL
        exact EXISTS ⟨t, vres, m2, CALL⟩))
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    rcases FORWARD.ec_mem_concrete_extends ge vargs m1 t vres m2
        m1' vargs' gm GEBIND CALL CEXT VARGS with
      ⟨t', vres', m2', _, CALL', _⟩
    exact ⟨t', vres', m2', CALL'⟩

/- The Lowerbound proof consumes only these two fields of the forward
external-call contract.  Keeping this adapter private lets the concrete
part follow the baseline proof without introducing the unrelated injection
development. -/
private structure concrete_extcall_properties (sem : extcall_sem) : Prop where
  forward : ∀ ge vargs m1 t vres m2 m1' vargs' gm,
    ge_binded ge m1' gm →
    sem ge vargs m1 t vres m2 →
    concrete_extends m1 m1' →
    val_intptrist m1' vargs vargs' →
    ∃ t' vres' m2',
      tr_rel (ev_rel gm) t t' ∧
      sem ge vargs' m1' t' vres' m2' ∧
      val_intptr m2' vres vres' ∧
      concrete_extends m2 m2' ∧
      Mem.unchanged_on (loc_out_of_bounds m1) m1' m2'
  determ : ∀ ge vargs m t1 vres1 m1 t2 vres2 m2,
    sem ge vargs m t1 vres1 m1 →
    sem ge vargs m t2 vres2 m2 →
    t1 = t2 ∧ vres1 = vres2 ∧ m1 = m2

private theorem concrete_forward_implies_backward
    (sem : extcall_sem) (FORWARD : concrete_extcall_properties sem) :
    ∀ ge vargs m1 t' vres' m2' m1' vargs' gm,
      ge_binded ge m1' gm →
      sem ge vargs' m1' t' vres' m2' →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      (∃ t vres m2,
        tr_rel (ev_rel gm) t t' ∧
        sem ge vargs m1 t vres m2 ∧
        val_intptr m2' vres vres' ∧
        concrete_extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
      (∀ t vres m2, ¬sem ge vargs m1 t vres m2) ∨
      (¬trace_intact t' ∧
        ∃ t vres1 m21,
          sem ge vargs m1 t vres1 m21 ∧
          ∃ tl, tr_rel (ev_rel gm) t (trace_cut_pterm t' ++ tl)) := by
  intro ge vargs m1 t' vres' m2' m1' vargs' gm
    GEBIND CALLTGT CEXT VARGS
  classical
  by_cases EXISTS : ∃ t vres m2, sem ge vargs m1 t vres m2
  · rcases EXISTS with ⟨t, vres, m2, CALLSRC⟩
    rcases FORWARD.forward ge vargs m1 t vres m2 m1' vargs' gm
        GEBIND CALLSRC CEXT VARGS with
      ⟨t'', vres'', m2'', TREL, CALLTGT', VRES, CEXT', UNCHANGED⟩
    rcases FORWARD.determ ge vargs' m1' t'' vres'' m2''
        t' vres' m2' CALLTGT' CALLTGT with ⟨HTR, HVRES, HMEM⟩
    subst t''
    subst vres''
    subst m2''
    exact Or.inl ⟨t, vres, m2, TREL, CALLSRC, VRES, CEXT', UNCHANGED⟩
  · exact Or.inr (Or.inl (by
      intro t vres m2 CALL
      exact EXISTS ⟨t, vres, m2, CALL⟩))

private theorem concrete_forward_implies_progress
    (sem : extcall_sem) (FORWARD : concrete_extcall_properties sem) :
    ∀ ge vargs m1 t vres m2 m1' vargs' gm,
      ge_binded ge m1' gm →
      sem ge vargs m1 t vres m2 →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      ∃ t'' vres' m2', sem ge vargs' m1' t'' vres' m2' := by
  intro ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  rcases FORWARD.forward ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS with ⟨t', vres', m2', _, CALL', _⟩
  exact ⟨t', vres', m2', CALL'⟩

private theorem known_builtin_concrete (bf : builtin_function) :
    concrete_extcall_properties (known_builtin_sem bf) := by
  constructor
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    cases CALL
    rename_i SEM
    have BIND := builtin_function_sem_binded bf m1' vargs vargs' VARGS
    unfold val_opt_binded at BIND
    rw [SEM] at BIND
    cases TARGET : builtin_function_sem bf vargs' with
    | none => simp only [TARGET] at BIND
    | some vres' =>
        simp only [TARGET] at BIND
        exact ⟨E0, vres', m1', List.Forall₂.nil,
          known_builtin_sem_intro vargs' vres' m1' TARGET,
          BIND, CEXT, Mem.unchanged_on_refl _ _⟩
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
    cases CALL1
    cases CALL2
    rename_i SEM1 SEM2
    have VRES : vres1 = vres2 := Option.some.inj (SEM1.symm.trans SEM2)
    exact ⟨rfl, VRES, rfl⟩

private theorem volatile_store_concrete (chunk : memory_chunk) :
    concrete_extcall_properties (volatile_store_sem chunk) := by
  constructor
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    cases CALL
    rename_i b ofs v addr TOPTR STORE
    cases VARGS with
    | val_intptr_cons _ addr' _ vargs' BINDADDR BINDS =>
        cases BINDS with
        | val_intptr_cons _ v' _ vargs'' BINDVAL BINDS' =>
            cases BINDS'
            have PERM := volatile_store_perm ge chunk m1 b ofs t v m2 STORE
            have TOPTR' := to_ptr_concrete_exnteds m1 m1' addr addr'
              b ofs Cur CEXT BINDADDR PERM TOPTR
            cases STORE with
            | volatile_store_vol =>
                rename_i id ev VLPERM VOLATILE SYMBOL MATCH
                have RESULT_BIND := load_result_binded chunk m1' v v' BINDVAL
                rcases eventval_match_binded ge ev (type_of_chunk chunk)
                    m1' (Val.load_result chunk v)
                    (Val.load_result chunk v') gm GEBIND MATCH RESULT_BIND with
                  ⟨ev', MATCH', EVREL⟩
                refine ⟨[Event_vstore chunk id ofs ev'], Vundef, m1',
                  ?_, ?_, val_intptr_undef _, CEXT,
                  Mem.unchanged_on_refl _ _⟩
                · exact List.Forall₂.cons
                    ⟨rfl, rfl, rfl, EVREL⟩ List.Forall₂.nil
                · apply volatile_store_sem_intro b ofs m1' v'
                    [Event_vstore chunk id ofs ev'] m1' addr' TOPTR'
                  exact volatile_store_vol chunk m1' b ofs id ev' v'
                    (concrete_extends_perm_implies m1 m1' CEXT b
                      (Ptrofs.unsigned ofs) Cur Nonempty VLPERM)
                    VOLATILE SYMBOL MATCH'
            | volatile_store_nonvol =>
                rename_i NONVOLATILE STORE
                obtain ⟨m2', STORE', CEXT'⟩ := store_concrete_extends
                  chunk m1 m1' b (Ptrofs.unsigned ofs) v m2 v'
                  CEXT STORE BINDVAL
                refine ⟨E0, Vundef, m2', List.Forall₂.nil, ?_,
                  val_intptr_undef _, CEXT', ?_⟩
                · exact volatile_store_sem_intro b ofs m1' v' E0 m2'
                    addr' TOPTR'
                    (volatile_store_nonvol chunk m1' b ofs v' m2'
                      NONVOLATILE STORE')
                · apply Mem.store_unchanged_on (loc_out_of_bounds m1)
                    chunk m1' b (Ptrofs.unsigned ofs) v' m2' STORE'
                  intro i LOWER UPPER OUT_OF_BOUNDS
                  apply OUT_OF_BOUNDS
                  apply Mem.perm_cur_max
                  apply Mem.perm_implies m1 b i Cur Writable Nonempty
                  · exact (Mem.store_valid_access_3 chunk m1 b
                      (Ptrofs.unsigned ofs) v m2 STORE).1 i LOWER UPPER
                  · exact perm_any_N Writable
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
    cases CALL1
    rename_i b1 ofs1 v addr TOPTR1 STORE1
    cases CALL2
    rename_i b2 ofs2 TOPTR2 STORE2
    have PTR : Vptr b1 ofs1 = Vptr b2 ofs2 :=
      Option.some.inj (TOPTR1.symm.trans TOPTR2)
    have BLOCK : b1 = b2 := val.Vptr.inj PTR |>.1
    have OFS : ofs1 = ofs2 := val.Vptr.inj PTR |>.2
    subst b2
    subst ofs2
    cases STORE1 with
    | volatile_store_vol =>
        rename_i id1 ev1 VLPERM1 VOL1 SYMBOL1 MATCH1
        cases STORE2 with
        | volatile_store_vol =>
            rename_i id2 ev2 VLPERM2 VOL2 SYMBOL2 MATCH2
            have ID : id1 = id2 :=
              ge.find_symbol_injective id1 id2 b1 SYMBOL1 SYMBOL2
            subst id2
            have EV : ev1 = ev2 := eventval_match_determ_2 ge ev1 ev2
              (type_of_chunk chunk) (Val.load_result chunk v) MATCH1 MATCH2
            subst ev2
            exact ⟨rfl, rfl, rfl⟩
        | volatile_store_nonvol =>
            rename_i NONVOL2 STORE2
            rw [VOL1] at NONVOL2
            contradiction
    | volatile_store_nonvol =>
        rename_i NONVOL1 STORE1
        cases STORE2 with
        | volatile_store_vol =>
            rename_i id2 ev2 VLPERM2 VOL2 SYMBOL2 MATCH2
            rw [NONVOL1] at VOL2
            contradiction
        | volatile_store_nonvol =>
            rename_i NONVOL2 STORE2
            have MEM : m1 = m2 := Option.some.inj (STORE1.symm.trans STORE2)
            exact ⟨rfl, rfl, MEM⟩

private theorem Vptrofs_injective (x y : ptrofs)
    (EQ : Vptrofs x = Vptrofs y) : x = y := by
  cases PTR64 : Archi.ptr64 with
  | false =>
      have VALUES : Ptrofs.to_int x = Ptrofs.to_int y := by
        simpa only [Vptrofs, PTR64, Bool.false_eq_true, if_false,
          val.Vint.injEq] using EQ
      calc
        x = Ptrofs.of_int (Ptrofs.to_int x) :=
          (Ptrofs.of_int_to_int x PTR64).symm
        _ = Ptrofs.of_int (Ptrofs.to_int y) := congrArg Ptrofs.of_int VALUES
        _ = y := Ptrofs.of_int_to_int y PTR64
  | true =>
      have VALUES : Ptrofs.to_int64 x = Ptrofs.to_int64 y := by
        simpa only [Vptrofs, PTR64, if_true, val.Vlong.injEq] using EQ
      calc
        x = Ptrofs.of_int64 (Ptrofs.to_int64 x) :=
          (Ptrofs.of_int64_to_int64 x PTR64).symm
        _ = Ptrofs.of_int64 (Ptrofs.to_int64 y) :=
          congrArg Ptrofs.of_int64 VALUES
        _ = y := Ptrofs.of_int64_to_int64 y PTR64

private theorem val_intptr_Vptrofs_eq (m : mem) (sz : ptrofs) (v : val)
    (BIND : val_intptr m (Vptrofs sz) v) : v = Vptrofs sz := by
  cases PTR64 : Archi.ptr64 with
  | false =>
      simp only [Vptrofs, PTR64, Bool.false_eq_true, if_false] at BIND ⊢
      cases BIND
      rfl
  | true =>
      simp only [Vptrofs, PTR64, if_true] at BIND ⊢
      cases BIND
      rfl

private theorem extcall_malloc_inv {ge : Senv.t} {vargs : List val}
    {m : mem} {t : trace} {vres : val} {m2 : mem}
    (CALL : extcall_malloc_sem ge vargs m t vres m2) :
    ∃ sz malloc_m b,
      vargs = [Vptrofs sz] ∧ t = E0 ∧ vres = Vptr b Ptrofs.zero ∧
      Mem.alloc m (-size_chunk Mptr) (Ptrofs.unsigned sz) =
        (malloc_m, b) ∧
      Mem.store Mptr malloc_m b (-size_chunk Mptr) (Vptrofs sz) =
        some m2 := by
  cases CALL
  rename_i sz malloc_m b ALLOC STORE
  exact ⟨sz, malloc_m, b, rfl, rfl, rfl, ALLOC, STORE⟩

private theorem extcall_malloc_concrete :
    concrete_extcall_properties extcall_malloc_sem := by
  constructor
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    rcases extcall_malloc_inv CALL with
      ⟨sz, malloc_m, b, ARGS, TRACE, RESULT, ALLOC, STORE⟩
    subst vargs
    subst t
    subst vres
    cases VARGS with
    | val_intptr_cons _ szv' _ vargs' BINDSZ BINDS =>
        cases BINDS
        have SZV := val_intptr_Vptrofs_eq m1' sz szv' BINDSZ
        subst szv'
        obtain ⟨malloc_m', ALLOC', CEXT_ALLOC⟩ := alloc_concrete_extends
          m1 m1' b (-size_chunk Mptr) (Ptrofs.unsigned sz)
          malloc_m CEXT ALLOC
        obtain ⟨m2', STORE', CEXT_STORE⟩ := store_concrete_extends
          Mptr malloc_m malloc_m' b (-size_chunk Mptr)
          (Vptrofs sz) m2 (Vptrofs sz) CEXT_ALLOC STORE
          (val_intptr_refl malloc_m' _)
        refine ⟨E0, Vptr b Ptrofs.zero, m2', List.Forall₂.nil,
          ?_, val_intptr_refl m2' _, CEXT_STORE, ?_⟩
        · exact extcall_malloc_sem_intro sz m1' malloc_m' b m2'
            ALLOC' STORE'
        · exact extcall_malloc_unchanged (loc_out_of_bounds m1)
            m1' malloc_m' b m2' sz ALLOC' STORE'
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
    rcases extcall_malloc_inv CALL1 with
      ⟨sz1, malloc1, b1, ARGS1, TRACE1, RESULT1, ALLOC1, STORE1⟩
    rcases extcall_malloc_inv CALL2 with
      ⟨sz2, malloc2, b2, ARGS2, TRACE2, RESULT2, ALLOC2, STORE2⟩
    have ARG_LIST : [Vptrofs sz1] = [Vptrofs sz2] := ARGS1.symm.trans ARGS2
    have SZ : sz1 = sz2 := Vptrofs_injective sz1 sz2
      (List.cons.inj ARG_LIST).1
    subst sz2
    have ALLOC_EQ : (malloc1, b1) = (malloc2, b2) :=
      ALLOC1.symm.trans ALLOC2
    have MALLOC : malloc1 = malloc2 := congrArg Prod.fst ALLOC_EQ
    have BLOCK : b1 = b2 := congrArg Prod.snd ALLOC_EQ
    subst malloc2
    subst b2
    have MEM : m1 = m2 := Option.some.inj (STORE1.symm.trans STORE2)
    exact ⟨TRACE1.trans TRACE2.symm,
      RESULT1.trans RESULT2.symm, MEM⟩

private theorem val_intptr_Vnullptr_eq (m : mem) (v : val)
    (BIND : val_intptr m Vnullptr v) : v = Vnullptr := by
  cases PTR64 : Archi.ptr64 with
  | false =>
      simp only [Vnullptr, PTR64, Bool.false_eq_true, if_false] at BIND ⊢
      cases BIND
      rfl
  | true =>
      simp only [Vnullptr, PTR64, if_true] at BIND ⊢
      cases BIND
      rfl

private theorem to_ptr_Vnullptr (m : mem) :
    Mem.to_ptr Vnullptr m = some Vnullptr := by
  cases PTR64 : Archi.ptr64 <;>
    simp [Mem.to_ptr, Vnullptr, PTR64, Int.eq, Int64.eq,
      wordEq, wordUnsigned, wordRepr]

private theorem extcall_free_inv {ge : Senv.t} {vargs : List val}
    {m : mem} {t : trace} {vres : val} {m2 : mem}
    (CALL : extcall_free_sem ge vargs m t vres m2) :
    (∃ b lo sz addr,
      vargs = [addr] ∧ t = E0 ∧ vres = Vundef ∧
      Mem.to_ptr addr m = some (Vptr b lo) ∧
      Mem.load Mptr m b (Ptrofs.unsigned lo - size_chunk Mptr) =
        some (Vptrofs sz) ∧
      Ptrofs.unsigned sz > 0 ∧
      Mem.free m b (Ptrofs.unsigned lo - size_chunk Mptr)
        (Ptrofs.unsigned lo + Ptrofs.unsigned sz) = some m2) ∨
    (vargs = [Vnullptr] ∧ t = E0 ∧ vres = Vundef ∧ m2 = m) := by
  cases CALL with
  | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOAD POSITIVE FREE =>
      exact Or.inl ⟨b, lo, sz, addr, rfl, rfl, rfl,
        TOPTR, LOAD, POSITIVE, FREE⟩
  | extcall_free_sem_null m =>
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

private theorem extcall_free_concrete :
    concrete_extcall_properties extcall_free_sem := by
  constructor
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    rcases extcall_free_inv CALL with PTR | NULL
    · rcases PTR with
        ⟨b, lo, sz, addr, ARGS, TRACE, RESULT, TOPTR, LOAD,
          POSITIVE, FREE⟩
      subst vargs
      subst t
      subst vres
      cases VARGS with
      | val_intptr_cons _ addr' _ vargs' BINDADDR BINDS =>
          cases BINDS
          have RANGE := Mem.free_range_perm m1 b
            (Ptrofs.unsigned lo - size_chunk Mptr)
            (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2 FREE
          have PERM_FREEABLE := RANGE (Ptrofs.unsigned lo)
            (by have := size_chunk_pos Mptr; omega) (by omega)
          have PERM := Mem.perm_implies m1 b (Ptrofs.unsigned lo) Cur
            Freeable Nonempty PERM_FREEABLE (perm_any_N Freeable)
          have TOPTR' := to_ptr_concrete_exnteds m1 m1' addr addr'
            b lo Cur CEXT BINDADDR PERM TOPTR
          obtain ⟨loaded', LOAD', BINDLOAD⟩ := load_concrete_extends
            Mptr m1 m1' b (Ptrofs.unsigned lo - size_chunk Mptr)
            (Vptrofs sz) CEXT LOAD
          have LOADED := val_intptr_Vptrofs_eq m1' sz loaded' BINDLOAD
          subst loaded'
          obtain ⟨m2', FREE', CEXT'⟩ := free_concrete_extends
            m1 m1' b (Ptrofs.unsigned lo - size_chunk Mptr)
            (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2 CEXT FREE
          refine ⟨E0, Vundef, m2', List.Forall₂.nil, ?_,
            val_intptr_undef _, CEXT', ?_⟩
          · exact extcall_free_sem_ptr b lo sz m1' m2' addr'
              TOPTR' LOAD' POSITIVE FREE'
          · apply Mem.free_unchanged_on (loc_out_of_bounds m1) m1' b
              (Ptrofs.unsigned lo - size_chunk Mptr)
              (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2' FREE'
            intro i LOWER UPPER OUT_OF_BOUNDS
            apply OUT_OF_BOUNDS
            apply Mem.perm_cur_max
            apply Mem.perm_implies m1 b i Cur Freeable Nonempty
            · exact RANGE i LOWER UPPER
            · exact perm_any_N Freeable
    · rcases NULL with ⟨ARGS, TRACE, RESULT, MEMORY⟩
      subst vargs
      subst t
      subst vres
      subst m2
      cases VARGS with
      | val_intptr_cons _ null' _ vargs' BINDNULL BINDS =>
          cases BINDS
          have NULL' := val_intptr_Vnullptr_eq m1' null' BINDNULL
          subst null'
          exact ⟨E0, Vundef, m1', List.Forall₂.nil,
            extcall_free_sem_null m1', val_intptr_undef _, CEXT,
            Mem.unchanged_on_refl _ _⟩
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
    rcases extcall_free_inv CALL1 with PTR1 | NULL1
    · rcases PTR1 with
        ⟨b1, lo1, sz1, addr1, ARGS1, TRACE1, RESULT1, TOPTR1,
          LOAD1, POSITIVE1, FREE1⟩
      rcases extcall_free_inv CALL2 with PTR2 | NULL2
      · rcases PTR2 with
          ⟨b2, lo2, sz2, addr2, ARGS2, TRACE2, RESULT2, TOPTR2,
            LOAD2, POSITIVE2, FREE2⟩
        have ADDRS : addr1 = addr2 :=
          (List.cons.inj (ARGS1.symm.trans ARGS2)).1
        subst addr2
        have PTRS : Vptr b1 lo1 = Vptr b2 lo2 :=
          Option.some.inj (TOPTR1.symm.trans TOPTR2)
        have BLOCK : b1 = b2 := (val.Vptr.inj PTRS).1
        have OFFSET : lo1 = lo2 := (val.Vptr.inj PTRS).2
        subst b2
        subst lo2
        have SIZES : Vptrofs sz1 = Vptrofs sz2 :=
          Option.some.inj (LOAD1.symm.trans LOAD2)
        have SIZE : sz1 = sz2 := Vptrofs_injective sz1 sz2 SIZES
        subst sz2
        have MEM : m1 = m2 := Option.some.inj (FREE1.symm.trans FREE2)
        exact ⟨TRACE1.trans TRACE2.symm,
          RESULT1.trans RESULT2.symm, MEM⟩
      · rcases NULL2 with ⟨ARGS2, TRACE2, RESULT2, MEMORY2⟩
        have ADDR : addr1 = Vnullptr :=
          (List.cons.inj (ARGS1.symm.trans ARGS2)).1
        subst addr1
        have IMPOSSIBLE : Vnullptr = Vptr b1 lo1 :=
          Option.some.inj ((to_ptr_Vnullptr m).symm.trans TOPTR1)
        cases PTR64 : Archi.ptr64 <;>
          simp only [Vnullptr, PTR64, Bool.false_eq_true, if_false,
            if_true] at IMPOSSIBLE
        all_goals cases IMPOSSIBLE
    · rcases NULL1 with ⟨ARGS1, TRACE1, RESULT1, MEMORY1⟩
      rcases extcall_free_inv CALL2 with PTR2 | NULL2
      · rcases PTR2 with
          ⟨b2, lo2, sz2, addr2, ARGS2, TRACE2, RESULT2, TOPTR2,
            LOAD2, POSITIVE2, FREE2⟩
        have ADDR : Vnullptr = addr2 :=
          (List.cons.inj (ARGS1.symm.trans ARGS2)).1
        subst addr2
        have IMPOSSIBLE : Vnullptr = Vptr b2 lo2 :=
          Option.some.inj ((to_ptr_Vnullptr m).symm.trans TOPTR2)
        cases PTR64 : Archi.ptr64 <;>
          simp only [Vnullptr, PTR64, Bool.false_eq_true, if_false,
            if_true] at IMPOSSIBLE
        all_goals cases IMPOSSIBLE
      · rcases NULL2 with ⟨ARGS2, TRACE2, RESULT2, MEMORY2⟩
        exact ⟨TRACE1.trans TRACE2.symm,
          RESULT1.trans RESULT2.symm,
          MEMORY1.trans MEMORY2.symm⟩

private theorem extcall_memcpy_concrete (sz al : _root_.Int) :
    concrete_extcall_properties (extcall_memcpy_sem sz al) := by
  constructor
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    cases CALL with
    | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' addr addr'
        SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
        DISJOINT LOAD STORE =>
        cases VARGS with
        | val_intptr_cons _ addr_tgt _ vargs' BINDADDR BINDS =>
            cases BINDS with
            | val_intptr_cons _ addr'_tgt _ vargs'' BINDADDR' BINDS' =>
                cases BINDS'
                have SRC_RANGE := Mem.loadbytes_range_perm m1 bsrc
                  (Ptrofs.unsigned osrc) sz bytes LOAD
                have SRC_READABLE := SRC_RANGE (Ptrofs.unsigned osrc)
                  (by omega) (by omega)
                have SRC_PERM := Mem.perm_implies m1 bsrc
                  (Ptrofs.unsigned osrc) Cur Readable Nonempty
                  SRC_READABLE (perm_any_N Readable)
                have LENGTH := Mem.loadbytes_length m1 bsrc
                  (Ptrofs.unsigned osrc) sz bytes LOAD
                have LENGTH_INT : _root_.Int.ofNat bytes.length = sz := by
                  rw [LENGTH]
                  simpa only [Int.ofNat_eq_coe] using
                    (Int.toNat_of_nonneg (by omega : 0 ≤ sz))
                have DST_RANGE := Mem.storebytes_range_perm m1 bdst
                  (Ptrofs.unsigned odst) bytes m2 STORE
                have DST_WRITABLE := DST_RANGE (Ptrofs.unsigned odst)
                  (by omega) (by omega)
                have DST_PERM := Mem.perm_implies m1 bdst
                  (Ptrofs.unsigned odst) Cur Writable Nonempty
                  DST_WRITABLE (perm_any_N Writable)
                have TOPTR1' := to_ptr_concrete_exnteds m1 m1'
                  addr addr_tgt bdst odst Cur CEXT BINDADDR DST_PERM TOPTR1
                have TOPTR2' := to_ptr_concrete_exnteds m1 m1'
                  addr' addr'_tgt bsrc osrc Cur CEXT BINDADDR' SRC_PERM TOPTR2
                obtain ⟨bytes', LOAD', BINDBYTES⟩ :=
                  loadbytes_concrete_extends m1 m1' bsrc
                    (Ptrofs.unsigned osrc) sz bytes CEXT LOAD
                obtain ⟨m2', STORE', CEXT'⟩ :=
                  storebytes_within_concrete_extends m1 m1' bdst
                    (Ptrofs.unsigned odst) bytes m2 bytes'
                    CEXT STORE BINDBYTES
                refine ⟨E0, Vundef, m2', List.Forall₂.nil, ?_,
                  val_intptr_undef _, CEXT', ?_⟩
                · exact extcall_memcpy_sem_intro bdst odst bsrc osrc m1'
                    bytes' m2' addr_tgt addr'_tgt SZ TOPTR1' TOPTR2'
                    ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
                    DISJOINT LOAD' STORE'
                · apply Mem.storebytes_unchanged_on (loc_out_of_bounds m1)
                    m1' bdst (Ptrofs.unsigned odst) bytes' m2' STORE'
                  intro i LOWER UPPER OUT_OF_BOUNDS
                  apply OUT_OF_BOUNDS
                  apply Mem.perm_cur_max
                  apply Mem.perm_implies m1 bdst i Cur Writable Nonempty
                  · apply DST_RANGE i LOWER
                    have LENGTHS := BINDBYTES.length_eq
                    rw [← LENGTHS] at UPPER
                    exact UPPER
                  · exact perm_any_N Writable
    | extcall_memcpy_sem_zero m addr addr' SZ =>
        cases VARGS with
        | val_intptr_cons _ addr_tgt _ vargs' BINDADDR BINDS =>
            cases BINDS with
            | val_intptr_cons _ addr'_tgt _ vargs'' BINDADDR' BINDS' =>
                cases BINDS'
                exact ⟨E0, Vundef, m1', List.Forall₂.nil,
                  extcall_memcpy_sem_zero m1' addr_tgt addr'_tgt SZ,
                  val_intptr_undef _, CEXT, Mem.unchanged_on_refl _ _⟩
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
    cases CALL1 with
    | extcall_memcpy_sem_intro bdst1 odst1 bsrc1 osrc1 m bytes1 m'
        addr1 addr1' SZ1 TOPTR11 TOPTR12 ALIGN1 NONNEG1 SIZE_ALIGNED1
        SRC_ALIGNED1 DST_ALIGNED1 DISJOINT1 LOAD1 STORE1 =>
        cases CALL2 with
        | extcall_memcpy_sem_intro bdst2 odst2 bsrc2 osrc2 m bytes2 m'
            addr2 addr2' SZ2 TOPTR21 TOPTR22 ALIGN2 NONNEG2 SIZE_ALIGNED2
            SRC_ALIGNED2 DST_ALIGNED2 DISJOINT2 LOAD2 STORE2 =>
            have PTR1 := Option.some.inj (TOPTR11.symm.trans TOPTR21)
            have PTR2 := Option.some.inj (TOPTR12.symm.trans TOPTR22)
            have BDST : bdst1 = bdst2 := (val.Vptr.inj PTR1).1
            have ODST : odst1 = odst2 := (val.Vptr.inj PTR1).2
            have BSRC : bsrc1 = bsrc2 := (val.Vptr.inj PTR2).1
            have OSRC : osrc1 = osrc2 := (val.Vptr.inj PTR2).2
            subst bdst2
            subst odst2
            subst bsrc2
            subst osrc2
            have BYTES : bytes1 = bytes2 := Option.some.inj
              (LOAD1.symm.trans LOAD2)
            subst bytes2
            have MEMORY : m1 = m2 := Option.some.inj
              (STORE1.symm.trans STORE2)
            exact ⟨rfl, rfl, MEMORY⟩
        | extcall_memcpy_sem_zero m addr2 addr2' SZ2 =>
            omega
    | extcall_memcpy_sem_zero m addr1 addr1' SZ1 =>
        cases CALL2 with
        | extcall_memcpy_sem_intro bdst2 odst2 bsrc2 osrc2 m bytes2 m'
            addr2 addr2' SZ2 TOPTR21 TOPTR22 ALIGN2 NONNEG2 SIZE_ALIGNED2
            SRC_ALIGNED2 DST_ALIGNED2 DISJOINT2 LOAD2 STORE2 =>
            omega
        | extcall_memcpy_sem_zero m addr2 addr2' SZ2 =>
            exact ⟨rfl, rfl, rfl⟩

private theorem capture_existing (m : mem) (b : block)
    (addr : _root_.Int)
    (CONCRETE : PTree.get b m.mem_concrete = some addr) :
    Mem.capture m b addr m := by
  apply Mem.capture.capture_intro (Mem.concrete_valid m b addr CONCRETE)
    rfl rfl rfl
  · intro NONE
    rw [CONCRETE] at NONE
    contradiction
  · intro previous_addr PREVIOUS
    have EQ : previous_addr = addr :=
      Option.some.inj (PREVIOUS.symm.trans CONCRETE)
    exact ⟨EQ, rfl⟩

private theorem extcall_capture_inv {ge : Senv.t} {vargs : List val}
    {m : mem} {t : trace} {vres : val} {m2 : mem}
    (CALL : extcall_capture_sem ge vargs m t vres m2) :
    (∃ b addr ofs,
      vargs = [Vptr b ofs] ∧ t = E0 ∧
      Mem.capture m b addr m2 ∧
      vres = if Archi.ptr64 then
        Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
      else Vint (Int.repr (addr + Ptrofs.unsigned ofs))) ∨
    (∃ b ofs,
      vargs = [Vptr b ofs] ∧ t = [Event_pterm] ∧
      vres = Vundef ∧ m2 = m ∧ Mem.capture_oom m b) ∨
    (∃ n,
      Archi.ptr64 = false ∧ vargs = [Vint n] ∧ t = E0 ∧
      vres = Vint n ∧ m2 = m) ∨
    (∃ n,
      Archi.ptr64 = true ∧ vargs = [Vlong n] ∧ t = E0 ∧
      vres = Vlong n ∧ m2 = m) := by
  cases CALL with
  | extcall_capture_sem_intro b m m' addr ofs v CAPTURE RET =>
      exact Or.inl ⟨b, addr, ofs, rfl, rfl, CAPTURE, RET⟩
  | extcall_capture_sem_fail b m ofs OOM =>
      exact Or.inr (Or.inl ⟨b, ofs, rfl, rfl, rfl, rfl, OOM⟩)
  | extcall_capture_int PTRSZ m n =>
      exact Or.inr (Or.inr (Or.inl ⟨n, PTRSZ, rfl, rfl, rfl, rfl⟩))
  | extcall_capture_long PTRSZ m n =>
      exact Or.inr (Or.inr (Or.inr ⟨n, PTRSZ, rfl, rfl, rfl, rfl⟩))

private theorem capture_ptr_int_backward
    (m m' : mem) (b : block) (ofs : ptrofs) (i : int)
    (CEXT : concrete_extends m m')
    (BIND : val_intptr m' (Vptr b ofs) (Vint i)) :
    ∃ m2 addr,
      Mem.capture m b addr m2 ∧ concrete_extends m2 m' ∧
      Vint i = if Archi.ptr64 then
        Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
      else Vint (Int.repr (addr + Ptrofs.unsigned ofs)) := by
  cases BIND with
  | val_intptr_ptr_int i b ofs BIT TOINT =>
      unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT
      cases CONCRETE : PTree.get b m'.mem_concrete with
      | none =>
          simp only [CONCRETE, Option.map_none] at TOINT
          cases TOINT
      | some addr =>
          have TARGET_CAPTURE := capture_existing m' b addr CONCRETE
          obtain ⟨m2, SOURCE_CAPTURE, CEXT'⟩ :=
            capture_concrete_extends m m' m' b addr CEXT TARGET_CAPTURE
          refine ⟨m2, addr, SOURCE_CAPTURE, CEXT', ?_⟩
          simp only [CONCRETE, Option.map_some, BIT, Bool.false_eq_true,
            if_false, Option.some.injEq, val.Vint.injEq] at TOINT
          rw [BIT]
          simp only [Bool.false_eq_true, if_false]
          exact congrArg Vint TOINT.symm

private theorem capture_ptr_long_backward
    (m m' : mem) (b : block) (ofs : ptrofs) (i : int64)
    (CEXT : concrete_extends m m')
    (BIND : val_intptr m' (Vptr b ofs) (Vlong i)) :
    ∃ m2 addr,
      Mem.capture m b addr m2 ∧ concrete_extends m2 m' ∧
      Vlong i = if Archi.ptr64 then
        Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
      else Vint (Int.repr (addr + Ptrofs.unsigned ofs)) := by
  cases BIND with
  | val_intptr_ptr_long i b ofs BIT TOINT =>
      unfold Mem.to_int Mem.ptr2int_v Mem.ptr2int at TOINT
      cases CONCRETE : PTree.get b m'.mem_concrete with
      | none =>
          simp only [CONCRETE, Option.map_none] at TOINT
          cases TOINT
      | some addr =>
          have TARGET_CAPTURE := capture_existing m' b addr CONCRETE
          obtain ⟨m2, SOURCE_CAPTURE, CEXT'⟩ :=
            capture_concrete_extends m m' m' b addr CEXT TARGET_CAPTURE
          refine ⟨m2, addr, SOURCE_CAPTURE, CEXT', ?_⟩
          simp only [CONCRETE, Option.map_some, BIT, if_true,
            Option.some.injEq, val.Vlong.injEq] at TOINT
          rw [BIT]
          simp only [if_true]
          exact congrArg Vlong TOINT.symm

private theorem extcall_capture_concrete_backward :
    ∀ ge vargs m1 t' vres' m2' m1' vargs' gm,
      ge_binded ge m1' gm →
      extcall_capture_sem ge vargs' m1' t' vres' m2' →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      (∃ t vres m2,
        tr_rel (ev_rel gm) t t' ∧
        extcall_capture_sem ge vargs m1 t vres m2 ∧
        val_intptr m2' vres vres' ∧
        concrete_extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
      (∀ t vres m2, ¬extcall_capture_sem ge vargs m1 t vres m2) ∨
      (¬trace_intact t' ∧
        ∃ t vres1 m21,
          extcall_capture_sem ge vargs m1 t vres1 m21 ∧
          ∃ tl, tr_rel (ev_rel gm) t (trace_cut_pterm t' ++ tl)) := by
  intro ge vargs m1 t' vres' m2' m1' vargs' gm
    GEBIND CALLTGT CEXT VARGS
  classical
  by_cases EXISTS : ∃ t vres m2,
      extcall_capture_sem ge vargs m1 t vres m2
  · rcases EXISTS with ⟨tsrc, vressrc, m2src, CALLSRC⟩
    rcases extcall_capture_inv CALLTGT with
      TARGET_SUCCESS | TARGET_FAIL | TARGET_INT | TARGET_LONG
    · rcases TARGET_SUCCESS with
        ⟨b, addr, ofs, TARGET_ARGS, TARGET_TRACE,
          TARGET_CAPTURE, TARGET_RESULT⟩
      subst vargs'
      subst t'
      subst vres'
      rcases extcall_capture_inv CALLSRC with
        SOURCE_SUCCESS | SOURCE_FAIL | SOURCE_INT | SOURCE_LONG
      · rcases SOURCE_SUCCESS with
          ⟨bs, addrs, ofss, SOURCE_ARGS, SOURCE_TRACE,
            SOURCE_CAPTURE, SOURCE_RESULT⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL =>
            cases TAIL
            cases HEAD
            obtain ⟨m2, CAPTURE, CEXT'⟩ := capture_concrete_extends
              m1 m1' m2' b addr CEXT TARGET_CAPTURE
            let result := if Archi.ptr64 then
              Vlong (Int64.repr (addr + Ptrofs.unsigned ofs))
              else Vint (Int.repr (addr + Ptrofs.unsigned ofs))
            exact Or.inl ⟨E0, result, m2, List.Forall₂.nil,
              extcall_capture_sem_intro b m1 m2 addr ofs result
                CAPTURE rfl,
              val_intptr_refl m2' result, CEXT',
              Mem.capture_unchanged_on (loc_out_of_bounds m1)
                m1' b addr m2' TARGET_CAPTURE⟩
      · rcases SOURCE_FAIL with
          ⟨bs, ofss, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY, OOM⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL =>
            cases TAIL
            cases HEAD
            obtain ⟨m2, CAPTURE, CEXT'⟩ := capture_concrete_extends
              m1 m1' m2' b addr CEXT TARGET_CAPTURE
            exact False.elim (OOM.2 addr m2 CAPTURE)
      · rcases SOURCE_INT with
          ⟨n, PTRSZ, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL => cases HEAD
      · rcases SOURCE_LONG with
          ⟨n, PTRSZ, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL => cases HEAD
    · rcases TARGET_FAIL with
        ⟨b, ofs, TARGET_ARGS, TARGET_TRACE, TARGET_RESULT,
          TARGET_MEMORY, TARGET_OOM⟩
      subst vargs'
      subst t'
      subst vres'
      subst m2'
      exact Or.inr (Or.inr ⟨by simp [trace_intact],
        ⟨tsrc, vressrc, m2src, CALLSRC,
          ⟨tsrc, by
            simpa only [trace_cut_pterm, List.nil_append] using
              tr_rel_refl (ev_rel gm) (ev_rel_refl gm) tsrc⟩⟩⟩)
    · rcases TARGET_INT with
        ⟨i, PTRSZ, TARGET_ARGS, TARGET_TRACE, TARGET_RESULT,
          TARGET_MEMORY⟩
      subst vargs'
      subst t'
      subst vres'
      subst m2'
      rcases extcall_capture_inv CALLSRC with
        SOURCE_SUCCESS | SOURCE_FAIL | SOURCE_INT | SOURCE_LONG
      · rcases SOURCE_SUCCESS with
          ⟨b, addr, ofs, SOURCE_ARGS, SOURCE_TRACE,
            SOURCE_CAPTURE, SOURCE_RESULT⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL =>
            cases TAIL
            obtain ⟨m2, addr', CAPTURE, CEXT', RET⟩ :=
              capture_ptr_int_backward m1 m1' b ofs i CEXT HEAD
            exact Or.inl ⟨E0, Vint i, m2, List.Forall₂.nil,
              extcall_capture_sem_intro b m1 m2 addr' ofs (Vint i)
                CAPTURE RET,
              val_intptr_int i, CEXT', Mem.unchanged_on_refl _ _⟩
      · rcases SOURCE_FAIL with
          ⟨b, ofs, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY, OOM⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL =>
            cases TAIL
            obtain ⟨m2, addr, CAPTURE, CEXT', RET⟩ :=
              capture_ptr_int_backward m1 m1' b ofs i CEXT HEAD
            exact False.elim (OOM.2 addr m2 CAPTURE)
      · rcases SOURCE_INT with
          ⟨n, PTRSZ_SRC, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL =>
            cases TAIL
            cases HEAD
            exact Or.inl ⟨E0, Vint i, m1, List.Forall₂.nil,
              extcall_capture_int PTRSZ_SRC m1 i,
              val_intptr_int i, CEXT, Mem.unchanged_on_refl _ _⟩
      · rcases SOURCE_LONG with
          ⟨n, PTRSZ_SRC, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL => cases HEAD
    · rcases TARGET_LONG with
        ⟨i, PTRSZ, TARGET_ARGS, TARGET_TRACE, TARGET_RESULT,
          TARGET_MEMORY⟩
      subst vargs'
      subst t'
      subst vres'
      subst m2'
      rcases extcall_capture_inv CALLSRC with
        SOURCE_SUCCESS | SOURCE_FAIL | SOURCE_INT | SOURCE_LONG
      · rcases SOURCE_SUCCESS with
          ⟨b, addr, ofs, SOURCE_ARGS, SOURCE_TRACE,
            SOURCE_CAPTURE, SOURCE_RESULT⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL =>
            cases TAIL
            obtain ⟨m2, addr', CAPTURE, CEXT', RET⟩ :=
              capture_ptr_long_backward m1 m1' b ofs i CEXT HEAD
            exact Or.inl ⟨E0, Vlong i, m2, List.Forall₂.nil,
              extcall_capture_sem_intro b m1 m2 addr' ofs (Vlong i)
                CAPTURE RET,
              val_intptr_long i, CEXT', Mem.unchanged_on_refl _ _⟩
      · rcases SOURCE_FAIL with
          ⟨b, ofs, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY, OOM⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL =>
            cases TAIL
            obtain ⟨m2, addr, CAPTURE, CEXT', RET⟩ :=
              capture_ptr_long_backward m1 m1' b ofs i CEXT HEAD
            exact False.elim (OOM.2 addr m2 CAPTURE)
      · rcases SOURCE_INT with
          ⟨n, PTRSZ_SRC, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL => cases HEAD
      · rcases SOURCE_LONG with
          ⟨n, PTRSZ_SRC, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
            SOURCE_MEMORY⟩
        subst vargs
        cases VARGS with
        | val_intptr_cons _ _ _ _ HEAD TAIL =>
            cases TAIL
            cases HEAD
            exact Or.inl ⟨E0, Vlong i, m1, List.Forall₂.nil,
              extcall_capture_long PTRSZ_SRC m1 i,
              val_intptr_long i, CEXT, Mem.unchanged_on_refl _ _⟩
  · exact Or.inr (Or.inl (by
      intro t vres m2 CALL
      exact EXISTS ⟨t, vres, m2, CALL⟩))

private theorem extcall_capture_concrete_progress :
    ∀ ge vargs m1 t vres m2 m1' vargs' gm,
      ge_binded ge m1' gm →
      extcall_capture_sem ge vargs m1 t vres m2 →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      ∃ t'' vres' m2', extcall_capture_sem ge vargs' m1' t'' vres' m2' := by
  intro ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  rcases extcall_capture_inv CALL with
    SOURCE_SUCCESS | SOURCE_FAIL | SOURCE_INT | SOURCE_LONG
  · rcases SOURCE_SUCCESS with
      ⟨b, addr, ofs, SOURCE_ARGS, SOURCE_TRACE,
        SOURCE_CAPTURE, SOURCE_RESULT⟩
    subst vargs
    cases VARGS with
    | val_intptr_cons _ target_arg _ target_args HEAD TAIL =>
        cases TAIL
        cases HEAD with
        | val_intptr_ptr_ptr =>
            rcases capture_concrete_extends_backward_progress
                m1 b addr m1' m2 CEXT SOURCE_CAPTURE with
              TARGET_CAPTURE | TARGET_OOM
            · rcases TARGET_CAPTURE with ⟨m2', addr', CAPTURE⟩
              let result := if Archi.ptr64 then
                Vlong (Int64.repr (addr' + Ptrofs.unsigned ofs))
                else Vint (Int.repr (addr' + Ptrofs.unsigned ofs))
              exact ⟨E0, result, m2',
                extcall_capture_sem_intro b m1' m2' addr' ofs result
                  CAPTURE rfl⟩
            · exact ⟨[Event_pterm], Vundef, m1',
                extcall_capture_sem_fail b m1' ofs TARGET_OOM⟩
        | val_intptr_ptr_int i b ofs BIT TOINT =>
            exact ⟨E0, Vint i, m1', extcall_capture_int BIT m1' i⟩
        | val_intptr_ptr_long i b ofs BIT TOINT =>
            exact ⟨E0, Vlong i, m1', extcall_capture_long BIT m1' i⟩
  · rcases SOURCE_FAIL with
      ⟨b, ofs, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
        SOURCE_MEMORY, OOM⟩
    subst vargs
    cases VARGS with
    | val_intptr_cons _ target_arg _ target_args HEAD TAIL =>
        cases TAIL
        cases HEAD with
        | val_intptr_ptr_ptr =>
            have TARGET_OOM : Mem.capture_oom m1' b := by
              constructor
              · have SOURCE_VALID := OOM.1
                unfold Mem.valid_block at SOURCE_VALID ⊢
                rw [← CEXT.same_nextblock]
                exact SOURCE_VALID
              · intro addr' m2' TARGET_CAPTURE
                obtain ⟨source_m2, SOURCE_CAPTURE, CEXT'⟩ :=
                  capture_concrete_extends m1 m1' m2' b addr'
                    CEXT TARGET_CAPTURE
                exact OOM.2 addr' source_m2 SOURCE_CAPTURE
            exact ⟨[Event_pterm], Vundef, m1',
              extcall_capture_sem_fail b m1' ofs TARGET_OOM⟩
        | val_intptr_ptr_int i b ofs BIT TOINT =>
            exact ⟨E0, Vint i, m1', extcall_capture_int BIT m1' i⟩
        | val_intptr_ptr_long i b ofs BIT TOINT =>
            exact ⟨E0, Vlong i, m1', extcall_capture_long BIT m1' i⟩
  · rcases SOURCE_INT with
      ⟨n, PTRSZ, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT, SOURCE_MEMORY⟩
    subst vargs
    cases VARGS with
    | val_intptr_cons _ target_arg _ target_args HEAD TAIL =>
        cases TAIL
        cases HEAD
        exact ⟨E0, Vint n, m1', extcall_capture_int PTRSZ m1' n⟩
  · rcases SOURCE_LONG with
      ⟨n, PTRSZ, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT, SOURCE_MEMORY⟩
    subst vargs
    cases VARGS with
    | val_intptr_cons _ target_arg _ target_args HEAD TAIL =>
        cases TAIL
        cases HEAD
        exact ⟨E0, Vlong n, m1', extcall_capture_long PTRSZ m1' n⟩

private theorem extcall_capture_no_undef (ge : Senv.t) (m : mem) :
    ∀ t vres m2, ¬extcall_capture_sem ge [Vundef] m t vres m2 := by
  intro t vres m2 CALL
  cases CALL

private theorem extcall_capture_no_invalid
    (ge : Senv.t) (m : mem) (b : block) (ofs : ptrofs)
    (INVALID : ¬Mem.valid_block m b) :
    ∀ t vres m2,
      ¬extcall_capture_sem ge [Vptr b ofs] m t vres m2 := by
  intro t vres m2 CALL
  cases CALL with
  | extcall_capture_sem_intro _ _ _ _ _ _ CAPTURE RET =>
      cases CAPTURE with
      | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
          exact INVALID VALID
  | extcall_capture_sem_fail _ _ _ OOM =>
      exact INVALID OOM.1

private theorem extcall_capture_mem_inject_backward :
    ∀ ge1 ge2 vargs m1 t vres' m2' f m1' vargs',
      symbols_inject f ge1 ge2 →
      extcall_capture_sem ge2 vargs' m1' t vres' m2' →
      Mem.inject f m1 m1' →
      Val.inject_list f vargs vargs' →
      (∃ f' vres m2,
        extcall_capture_sem ge1 vargs m1 t vres m2 ∧
        Val.inject f' vres vres' ∧
        Mem.inject f' m2 m2' ∧
        Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
        Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
        inject_incr f f' ∧ inject_separated f f' m1 m1') ∨
      (∀ t' vres m2,
        ¬extcall_capture_sem ge1 vargs m1 t' vres m2) ∨
      (¬trace_intact t ∧
        ∃ t' vres1 m21,
          extcall_capture_sem ge1 vargs m1 t' vres1 m21 ∧
          ∃ tl, t' = trace_cut_pterm t ++ tl) := by
  intro ge1 ge2 vargs m1 t vres' m2' f m1' vargs'
    SYMBOLS CALLTGT MEM_INJECT ARGS_INJECT
  rcases extcall_capture_inv CALLTGT with
    TARGET_SUCCESS | TARGET_FAIL | TARGET_INT | TARGET_LONG
  · rcases TARGET_SUCCESS with
      ⟨targetBlock, targetAddr, targetOfs, TARGET_ARGS, TARGET_TRACE,
        TARGET_CAPTURE, TARGET_RESULT⟩
    subst vargs'
    subst t
    subst vres'
    cases ARGS_INJECT with
    | inject_list_cons sourceArg _ sourceTail _ HEAD TAIL =>
        cases TAIL
        cases HEAD with
        | val_inject_undef =>
            exact Or.inr (Or.inl
              (extcall_capture_no_undef ge1 m1))
        | inject_ptr sourceBlock sourceOfs _ _ delta MAP OFFSET =>
            let sourceAddr := targetAddr + delta
            have TARGET_CAPTURE_SHIFTED :
                Mem.capture m1' targetBlock (sourceAddr - delta) m2' := by
              have ADDRESS_EQ : sourceAddr - delta = targetAddr := by
                unfold sourceAddr
                omega
              rw [ADDRESS_EQ]
              exact TARGET_CAPTURE
            rcases capture_injects_backward m1' targetBlock m2' f m1
                sourceBlock sourceOfs targetOfs delta sourceAddr MAP
                TARGET_CAPTURE_SHIFTED MEM_INJECT
                (Val.inject_ptr sourceBlock sourceOfs targetBlock targetOfs
                  delta MAP OFFSET) with
              ⟨f', m2, SOURCE_CAPTURE, FINAL_INJECT, SOURCE_UNCHANGED,
                TARGET_UNCHANGED, INCR, SEPARATED⟩
            let sourceResult := if Archi.ptr64 then
              Vlong (Int64.repr (sourceAddr + Ptrofs.unsigned sourceOfs))
              else Vint (Int.repr
                (sourceAddr + Ptrofs.unsigned sourceOfs))
            have RESULT_INJECT : Val.inject f' sourceResult
                (if Archi.ptr64 then
                  Vlong (Int64.repr
                    (targetAddr + Ptrofs.unsigned targetOfs))
                else Vint (Int.repr
                  (targetAddr + Ptrofs.unsigned targetOfs))) := by
              exact capture_result_inject f f' m1 m2 m1' m2'
                sourceBlock targetBlock sourceOfs targetOfs
                sourceAddr targetAddr SOURCE_CAPTURE TARGET_CAPTURE
                FINAL_INJECT INCR
                (Val.inject_ptr sourceBlock sourceOfs targetBlock targetOfs
                  delta MAP OFFSET)
            apply Or.inl
            refine ⟨f', sourceResult, m2, ?_, RESULT_INJECT,
              FINAL_INJECT, SOURCE_UNCHANGED, TARGET_UNCHANGED,
              INCR, SEPARATED⟩
            exact extcall_capture_sem_intro sourceBlock m1 m2 sourceAddr
              sourceOfs sourceResult SOURCE_CAPTURE rfl
  · rcases TARGET_FAIL with
      ⟨targetBlock, targetOfs, TARGET_ARGS, TARGET_TRACE, TARGET_RESULT,
        TARGET_MEMORY, TARGET_OOM⟩
    subst vargs'
    subst t
    subst vres'
    subst m2'
    cases ARGS_INJECT with
    | inject_list_cons sourceArg _ sourceTail _ HEAD TAIL =>
        cases TAIL
        cases HEAD with
        | val_inject_undef =>
            exact Or.inr (Or.inl
              (extcall_capture_no_undef ge1 m1))
        | inject_ptr sourceBlock sourceOfs _ _ delta MAP OFFSET =>
            classical
            by_cases SOURCE_VALID : Mem.valid_block m1 sourceBlock
            · by_cases SOURCE_EXISTS :
                  ∃ sourceAddr sourceMem,
                    Mem.capture m1 sourceBlock sourceAddr sourceMem
              · rcases SOURCE_EXISTS with
                  ⟨sourceAddr, sourceMem, SOURCE_CAPTURE⟩
                let sourceResult := if Archi.ptr64 then
                  Vlong (Int64.repr
                    (sourceAddr + Ptrofs.unsigned sourceOfs))
                  else Vint (Int.repr
                    (sourceAddr + Ptrofs.unsigned sourceOfs))
                apply Or.inr
                apply Or.inr
                constructor
                · intro INTACT
                  exact INTACT (by simp)
                · refine ⟨E0, sourceResult, sourceMem, ?_, E0, rfl⟩
                  exact extcall_capture_sem_intro sourceBlock m1 sourceMem
                    sourceAddr sourceOfs sourceResult SOURCE_CAPTURE rfl
              · have SOURCE_OOM : Mem.capture_oom m1 sourceBlock := by
                  constructor
                  · exact SOURCE_VALID
                  · intro sourceAddr sourceMem SOURCE_CAPTURE
                    exact SOURCE_EXISTS
                      ⟨sourceAddr, sourceMem, SOURCE_CAPTURE⟩
                apply Or.inr
                apply Or.inr
                constructor
                · intro INTACT
                  exact INTACT (by simp)
                · refine ⟨[Event_pterm], Vundef, m1, ?_,
                    [Event_pterm], rfl⟩
                  exact extcall_capture_sem_fail sourceBlock m1 sourceOfs
                    SOURCE_OOM
            · exact Or.inr (Or.inl
                (extcall_capture_no_invalid ge1 m1 sourceBlock sourceOfs
                  SOURCE_VALID))
  · rcases TARGET_INT with
      ⟨n, PTRSZ, TARGET_ARGS, TARGET_TRACE, TARGET_RESULT, TARGET_MEMORY⟩
    subst vargs'
    subst t
    subst vres'
    subst m2'
    cases ARGS_INJECT with
    | inject_list_cons sourceArg _ sourceTail _ HEAD TAIL =>
        cases TAIL
        cases HEAD with
        | val_inject_undef =>
            exact Or.inr (Or.inl
              (extcall_capture_no_undef ge1 m1))
        | inject_int =>
            apply Or.inl
            exact ⟨f, Vint n, m1, extcall_capture_int PTRSZ m1 n,
              Val.inject_int n, MEM_INJECT,
              Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
              inject_incr_refl f, by
                intro source target delta NONE SOME
                rw [NONE] at SOME
                contradiction⟩
  · rcases TARGET_LONG with
      ⟨n, PTRSZ, TARGET_ARGS, TARGET_TRACE, TARGET_RESULT, TARGET_MEMORY⟩
    subst vargs'
    subst t
    subst vres'
    subst m2'
    cases ARGS_INJECT with
    | inject_list_cons sourceArg _ sourceTail _ HEAD TAIL =>
        cases TAIL
        cases HEAD with
        | val_inject_undef =>
            exact Or.inr (Or.inl
              (extcall_capture_no_undef ge1 m1))
        | inject_long =>
            apply Or.inl
            exact ⟨f, Vlong n, m1, extcall_capture_long PTRSZ m1 n,
              Val.inject_long n, MEM_INJECT,
              Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
              inject_incr_refl f, by
                intro source target delta NONE SOME
                rw [NONE] at SOME
                contradiction⟩

private theorem extcall_capture_mem_inject_progress :
    ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
      symbols_inject f ge1 ge2 →
      extcall_capture_sem ge1 vargs m1 t vres m2 →
      Mem.inject f m1 m1' →
      Val.inject_list f vargs vargs' →
      ∃ t'' vres' m2',
        extcall_capture_sem ge2 vargs' m1' t'' vres' m2' := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALLSRC MEM_INJECT ARGS_INJECT
  rcases extcall_capture_inv CALLSRC with
    SOURCE_SUCCESS | SOURCE_FAIL | SOURCE_INT | SOURCE_LONG
  · rcases SOURCE_SUCCESS with
      ⟨sourceBlock, sourceAddr, sourceOfs, SOURCE_ARGS, SOURCE_TRACE,
        SOURCE_CAPTURE, SOURCE_RESULT⟩
    subst vargs
    cases ARGS_INJECT with
    | inject_list_cons _ targetArg _ targetTail HEAD TAIL =>
        cases TAIL
        cases HEAD with
        | inject_ptr _ _ targetBlock targetOfs delta MAP OFFSET =>
            rcases capture_injects_backward_progress m1 sourceBlock
                sourceAddr m1' f m2 targetBlock sourceOfs targetOfs delta
                MAP SOURCE_CAPTURE MEM_INJECT
                (Val.inject_ptr sourceBlock sourceOfs targetBlock targetOfs
                  delta MAP OFFSET) with
              TARGET_CAPTURE | TARGET_OOM
            · rcases TARGET_CAPTURE with
                ⟨targetMem, targetAddr, CAPTURE⟩
              let targetResult := if Archi.ptr64 then
                Vlong (Int64.repr
                  (targetAddr + Ptrofs.unsigned targetOfs))
                else Vint (Int.repr
                  (targetAddr + Ptrofs.unsigned targetOfs))
              exact ⟨E0, targetResult, targetMem,
                extcall_capture_sem_intro targetBlock m1' targetMem
                  targetAddr targetOfs targetResult CAPTURE rfl⟩
            · exact ⟨[Event_pterm], Vundef, m1',
                extcall_capture_sem_fail targetBlock m1' targetOfs
                  TARGET_OOM⟩
  · rcases SOURCE_FAIL with
      ⟨sourceBlock, sourceOfs, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT,
        SOURCE_MEMORY, SOURCE_OOM⟩
    subst vargs
    cases ARGS_INJECT with
    | inject_list_cons _ targetArg _ targetTail HEAD TAIL =>
        cases TAIL
        cases HEAD with
        | inject_ptr _ _ targetBlock targetOfs delta MAP OFFSET =>
            have TARGET_OOM : Mem.capture_oom m1' targetBlock := by
              constructor
              · exact Mem.valid_block_inject_2 f m1 m1' sourceBlock
                  targetBlock delta MAP MEM_INJECT
              · intro targetAddr targetMem TARGET_CAPTURE
                let sourceAddr := targetAddr + delta
                have TARGET_CAPTURE_SHIFTED :
                    Mem.capture m1' targetBlock
                      (sourceAddr - delta) targetMem := by
                  have ADDRESS_EQ : sourceAddr - delta = targetAddr := by
                    unfold sourceAddr
                    omega
                  rw [ADDRESS_EQ]
                  exact TARGET_CAPTURE
                rcases capture_injects_backward m1' targetBlock targetMem f
                    m1 sourceBlock sourceOfs targetOfs delta sourceAddr MAP
                    TARGET_CAPTURE_SHIFTED MEM_INJECT
                    (Val.inject_ptr sourceBlock sourceOfs targetBlock
                      targetOfs delta MAP OFFSET) with
                  ⟨f', sourceMem, SOURCE_CAPTURE, FINAL_INJECT,
                    SOURCE_UNCHANGED, TARGET_UNCHANGED, INCR, SEPARATED⟩
                exact SOURCE_OOM.2 sourceAddr sourceMem SOURCE_CAPTURE
            exact ⟨[Event_pterm], Vundef, m1',
              extcall_capture_sem_fail targetBlock m1' targetOfs
                TARGET_OOM⟩
  · rcases SOURCE_INT with
      ⟨n, PTRSZ, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT, SOURCE_MEMORY⟩
    subst vargs
    cases ARGS_INJECT with
    | inject_list_cons _ targetArg _ targetTail HEAD TAIL =>
        cases TAIL
        cases HEAD
        exact ⟨E0, Vint n, m1', extcall_capture_int PTRSZ m1' n⟩
  · rcases SOURCE_LONG with
      ⟨n, PTRSZ, SOURCE_ARGS, SOURCE_TRACE, SOURCE_RESULT, SOURCE_MEMORY⟩
    subst vargs
    cases ARGS_INJECT with
    | inject_list_cons _ targetArg _ targetTail HEAD TAIL =>
        cases TAIL
        cases HEAD
        exact ⟨E0, Vlong n, m1', extcall_capture_long PTRSZ m1' n⟩
private theorem volatile_load_sem_concrete_backward (chunk : memory_chunk) :
    ∀ ge vargs m1 t' vres' m2' m1' vargs' gm,
      ge_binded ge m1' gm →
      volatile_load_sem chunk ge vargs' m1' t' vres' m2' →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      (∃ t vres m2,
        tr_rel (ev_rel gm) t t' ∧
        volatile_load_sem chunk ge vargs m1 t vres m2 ∧
        val_intptr m2' vres vres' ∧
        concrete_extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
      (∀ t vres m2, ¬volatile_load_sem chunk ge vargs m1 t vres m2) ∨
      (¬trace_intact t' ∧
        ∃ t vres1 m21,
          volatile_load_sem chunk ge vargs m1 t vres1 m21 ∧
          ∃ tl, tr_rel (ev_rel gm) t (trace_cut_pterm t' ++ tl)) := by
  intro ge vargs m1 t' vres' m2' m1' vargs' gm
    GEBIND CALLTGT CEXT VARGS
  classical
  by_cases EXISTS : ∃ t vres m2,
      volatile_load_sem chunk ge vargs m1 t vres m2
  · rcases EXISTS with ⟨tsrc, vressrc, m2src, CALLSRC⟩
    cases CALLTGT
    rename_i b' ofs' addr' TOPTRTGT LOADTGT
    cases CALLSRC
    rename_i b ofs addr TOPTRSRC LOADSRC
    cases VARGS with
    | val_intptr_cons _ _ _ _ HEAD TAIL =>
        cases TAIL
        have PERM := volatile_load_perm ge chunk m1 b ofs
          tsrc vressrc LOADSRC
        have TOPTRTGT' := to_ptr_concrete_exnteds m1 m2' addr addr'
          b ofs Cur CEXT HEAD PERM TOPTRSRC
        have POINTERS : Vptr b ofs = Vptr b' ofs' :=
          Option.some.inj (TOPTRTGT'.symm.trans TOPTRTGT)
        have BLOCK : b = b' := (val.Vptr.inj POINTERS).1
        have OFFSET : ofs = ofs' := (val.Vptr.inj POINTERS).2
        subst b'
        subst ofs'
        rcases volatile_load_concrete_extends_backward ge chunk m1 b ofs
            t' vres' m2' LOADTGT CEXT with BACK | FAIL
        · rcases BACK with ⟨vres, LOAD, BIND⟩
          exact Or.inl ⟨t', vres, m1,
            tr_rel_refl (ev_rel gm) (ev_rel_refl gm) t',
            volatile_load_sem_intro b ofs m1 t' vres addr TOPTRSRC LOAD,
            BIND, CEXT, Mem.unchanged_on_refl _ _⟩
        · exact False.elim (FAIL tsrc vressrc LOADSRC)
  · exact Or.inr (Or.inl (by
      intro t vres m2 CALL
      exact EXISTS ⟨t, vres, m2, CALL⟩))

private theorem volatile_load_sem_concrete_progress (chunk : memory_chunk) :
    ∀ ge vargs m1 t vres m2 m1' vargs' gm,
      ge_binded ge m1' gm →
      volatile_load_sem chunk ge vargs m1 t vres m2 →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      ∃ t'' vres' m2',
        volatile_load_sem chunk ge vargs' m1' t'' vres' m2' := by
  intro ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  cases CALL
  rename_i b ofs addr TOPTR LOAD
  cases VARGS with
  | val_intptr_cons _ addr' _ vargs' HEAD TAIL =>
      cases TAIL
      have PERM := volatile_load_perm ge chunk m1 b ofs t vres LOAD
      have TOPTR' := to_ptr_concrete_exnteds m1 m1' addr addr'
        b ofs Cur CEXT HEAD PERM TOPTR
      obtain ⟨vres', LOAD', BIND⟩ := volatile_load_concrete_extends
        ge chunk m1 b ofs t vres m1' LOAD CEXT
      exact ⟨t, vres', m1',
        volatile_load_sem_intro b ofs m1' t vres' addr' TOPTR' LOAD'⟩

private theorem extcall_debug_concrete :
    concrete_extcall_properties extcall_debug_sem := by
  constructor
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    cases CALL
    exact ⟨E0, Vundef, m1', List.Forall₂.nil,
      extcall_debug_sem_intro vargs' m1', val_intptr_undef _, CEXT,
      Mem.unchanged_on_refl _ _⟩
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
    cases CALL1
    cases CALL2
    exact ⟨rfl, rfl, rfl⟩

private theorem extcall_annot_concrete (text : String) (targs : List typ) :
    concrete_extcall_properties (extcall_annot_sem text targs) := by
  constructor
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    cases CALL
    rename_i args MATCH
    rcases eventval_list_match_binded ge args targs m1' vargs vargs' gm
        GEBIND MATCH VARGS with ⟨args', MATCH', REL⟩
    refine ⟨[Event_annot text args'], Vundef, m1', ?_, ?_,
      val_intptr_undef _, CEXT, Mem.unchanged_on_refl _ _⟩
    · exact List.Forall₂.cons ⟨rfl, REL⟩ List.Forall₂.nil
    · exact extcall_annot_sem_intro vargs' m1' args' MATCH'
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
    cases CALL1
    rename_i args1 MATCH1
    cases CALL2
    rename_i args2 MATCH2
    have ARGS := eventval_list_match_determ_2 ge args1 targs vargs
      MATCH1 args2 MATCH2
    subst args2
    exact ⟨rfl, rfl, rfl⟩

private theorem extcall_annot_val_concrete (text : String) (targ : typ) :
    concrete_extcall_properties (extcall_annot_val_sem text targ) := by
  constructor
  · intro ge vargs m1 t vres m2 m1' vargs' gm
      GEBIND CALL CEXT VARGS
    cases CALL
    rename_i arg MATCH
    cases VARGS with
    | val_intptr_cons _ varg' _ tail HEAD TAIL =>
        cases TAIL
        rcases eventval_match_binded ge arg targ m1' vres varg' gm
            GEBIND MATCH HEAD with ⟨arg', MATCH', REL⟩
        refine ⟨[Event_annot text [arg']], varg', m1', ?_, ?_,
          HEAD, CEXT, Mem.unchanged_on_refl _ _⟩
        · exact List.Forall₂.cons
            ⟨rfl, List.Forall₂.cons REL List.Forall₂.nil⟩
            List.Forall₂.nil
        · exact extcall_annot_val_sem_intro varg' m1' arg' MATCH'
  · intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
    cases CALL1
    rename_i arg1 MATCH1
    cases CALL2
    rename_i arg2 MATCH2
    have ARG := eventval_match_determ_2 ge arg1 arg2 targ vres1
      MATCH1 MATCH2
    subst arg2
    exact ⟨rfl, rfl, rfl⟩

theorem external_call_concrete_extends_backward (ef : external_function) :
    ∀ ge vargs m1 t' vres' m2' m1' vargs' gm,
      ge_binded ge m1' gm →
      external_call ef ge vargs' m1' t' vres' m2' →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      (∃ t vres m2,
        tr_rel (ev_rel gm) t t' ∧
        external_call ef ge vargs m1 t vres m2 ∧
        val_intptr m2' vres vres' ∧
        concrete_extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
      (∀ t vres m2, ¬external_call ef ge vargs m1 t vres m2) ∨
      (¬trace_intact t' ∧
        ∃ t vres1 m21,
          external_call ef ge vargs m1 t vres1 m21 ∧
          ∃ tl, tr_rel (ev_rel gm) t (trace_cut_pterm t' ++ tl)) := by
  intro ge vargs m1 t' vres' m2' m1' vargs' gm
    GEBIND CALLTGT CEXT VARGS
  cases ef with
  | EF_external name sg =>
      exact (external_functions_properties name sg).ec_concrete_extends_backward
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_builtin name sg =>
      change builtin_or_external_sem name sg ge vargs' m1' t' vres' m2'
        at CALLTGT
      change
        (∃ t vres m2,
          tr_rel (ev_rel gm) t t' ∧
          builtin_or_external_sem name sg ge vargs m1 t vres m2 ∧
          val_intptr m2' vres vres' ∧ concrete_extends m2 m2' ∧
          Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
        (∀ t vres m2,
          ¬builtin_or_external_sem name sg ge vargs m1 t vres m2) ∨
        (¬trace_intact t' ∧
          ∃ t vres1 m21,
            builtin_or_external_sem name sg ge vargs m1 t vres1 m21 ∧
            ∃ tl, tr_rel (ev_rel gm) t (trace_cut_pterm t' ++ tl))
      unfold builtin_or_external_sem at CALLTGT ⊢
      cases LOOKUP : lookup_builtin_function name sg with
      | some bf =>
        simp only [LOOKUP] at CALLTGT ⊢
        exact concrete_forward_implies_backward
          (known_builtin_sem bf) (known_builtin_concrete bf)
          ge vargs m1 t' vres' m2' m1' vargs' gm
          GEBIND CALLTGT CEXT VARGS
      | none =>
        simp only [LOOKUP] at CALLTGT ⊢
        exact (external_functions_properties name sg).ec_concrete_extends_backward
          ge vargs m1 t' vres' m2' m1' vargs' gm
          GEBIND CALLTGT CEXT VARGS
  | EF_runtime name sg =>
      change builtin_or_external_sem name sg ge vargs' m1' t' vres' m2'
        at CALLTGT
      change
        (∃ t vres m2,
          tr_rel (ev_rel gm) t t' ∧
          builtin_or_external_sem name sg ge vargs m1 t vres m2 ∧
          val_intptr m2' vres vres' ∧ concrete_extends m2 m2' ∧
          Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
        (∀ t vres m2,
          ¬builtin_or_external_sem name sg ge vargs m1 t vres m2) ∨
        (¬trace_intact t' ∧
          ∃ t vres1 m21,
            builtin_or_external_sem name sg ge vargs m1 t vres1 m21 ∧
            ∃ tl, tr_rel (ev_rel gm) t (trace_cut_pterm t' ++ tl))
      unfold builtin_or_external_sem at CALLTGT ⊢
      cases LOOKUP : lookup_builtin_function name sg with
      | some bf =>
        simp only [LOOKUP] at CALLTGT ⊢
        exact concrete_forward_implies_backward
          (known_builtin_sem bf) (known_builtin_concrete bf)
          ge vargs m1 t' vres' m2' m1' vargs' gm
          GEBIND CALLTGT CEXT VARGS
      | none =>
        simp only [LOOKUP] at CALLTGT ⊢
        exact (external_functions_properties name sg).ec_concrete_extends_backward
          ge vargs m1 t' vres' m2' m1' vargs' gm
          GEBIND CALLTGT CEXT VARGS
  | EF_vload chunk =>
      exact volatile_load_sem_concrete_backward chunk
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_vstore chunk =>
      exact concrete_forward_implies_backward
        (volatile_store_sem chunk) (volatile_store_concrete chunk)
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_malloc =>
      exact concrete_forward_implies_backward
        extcall_malloc_sem extcall_malloc_concrete
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_free =>
      exact concrete_forward_implies_backward
        extcall_free_sem extcall_free_concrete
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_memcpy sz al =>
      exact concrete_forward_implies_backward
        (extcall_memcpy_sem sz al) (extcall_memcpy_concrete sz al)
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_annot kind text targs =>
      exact concrete_forward_implies_backward
        (extcall_annot_sem text targs) (extcall_annot_concrete text targs)
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_annot_val kind text targ =>
      exact concrete_forward_implies_backward
        (extcall_annot_val_sem text targ)
        (extcall_annot_val_concrete text targ)
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_inline_asm text sg clobbers =>
      exact (inline_assembly_properties text sg).ec_concrete_extends_backward
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_debug kind text targs =>
      exact concrete_forward_implies_backward
        extcall_debug_sem extcall_debug_concrete
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS
  | EF_capture =>
      exact extcall_capture_concrete_backward
        ge vargs m1 t' vres' m2' m1' vargs' gm
        GEBIND CALLTGT CEXT VARGS

theorem external_call_concrete_extends_backward_progress
    (ef : external_function) :
    ∀ ge vargs m1 t vres m2 m1' vargs' gm,
      ge_binded ge m1' gm →
      external_call ef ge vargs m1 t vres m2 →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      ∃ t'' vres' m2',
        external_call ef ge vargs' m1' t'' vres' m2' := by
  intro ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  cases ef with
  | EF_external name sg =>
      exact (external_functions_properties name sg).ec_concrete_extends_backward_progress
          ge vargs m1 t vres m2
          m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_builtin name sg =>
      change builtin_or_external_sem name sg ge vargs m1 t vres m2 at CALL
      change ∃ t'' vres' m2',
        builtin_or_external_sem name sg ge vargs' m1' t'' vres' m2'
      unfold builtin_or_external_sem at CALL ⊢
      cases LOOKUP : lookup_builtin_function name sg with
      | some bf =>
        simp only [LOOKUP] at CALL ⊢
        exact concrete_forward_implies_progress
          (known_builtin_sem bf) (known_builtin_concrete bf)
          ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
      | none =>
        simp only [LOOKUP] at CALL ⊢
        exact (external_functions_properties name sg).ec_concrete_extends_backward_progress
            ge vargs m1 t vres m2
            m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_runtime name sg =>
      change builtin_or_external_sem name sg ge vargs m1 t vres m2 at CALL
      change ∃ t'' vres' m2',
        builtin_or_external_sem name sg ge vargs' m1' t'' vres' m2'
      unfold builtin_or_external_sem at CALL ⊢
      cases LOOKUP : lookup_builtin_function name sg with
      | some bf =>
        simp only [LOOKUP] at CALL ⊢
        exact concrete_forward_implies_progress
          (known_builtin_sem bf) (known_builtin_concrete bf)
          ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
      | none =>
        simp only [LOOKUP] at CALL ⊢
        exact (external_functions_properties name sg).ec_concrete_extends_backward_progress
            ge vargs m1 t vres m2
            m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_vload chunk =>
      exact volatile_load_sem_concrete_progress chunk
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_vstore chunk =>
      exact concrete_forward_implies_progress
        (volatile_store_sem chunk) (volatile_store_concrete chunk)
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_malloc =>
      exact concrete_forward_implies_progress
        extcall_malloc_sem extcall_malloc_concrete
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_free =>
      exact concrete_forward_implies_progress
        extcall_free_sem extcall_free_concrete
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_memcpy sz al =>
      exact concrete_forward_implies_progress
        (extcall_memcpy_sem sz al) (extcall_memcpy_concrete sz al)
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_annot kind text targs =>
      exact concrete_forward_implies_progress
        (extcall_annot_sem text targs) (extcall_annot_concrete text targs)
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_annot_val kind text targ =>
      exact concrete_forward_implies_progress
        (extcall_annot_val_sem text targ)
        (extcall_annot_val_concrete text targ)
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_inline_asm text sg clobbers =>
      exact (inline_assembly_properties text sg).ec_concrete_extends_backward_progress
          ge vargs m1 t vres m2
          m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_debug kind text targs =>
      exact concrete_forward_implies_progress
        extcall_debug_sem extcall_debug_concrete
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_capture =>
      exact extcall_capture_concrete_progress
        ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS

private def extcall_mem_extends_property (sem : extcall_sem) : Prop :=
  ∀ ge vargs m1 t vres m2 m1' vargs',
    sem ge vargs m1 t vres m2 →
    Mem.extends m1 m1' →
    Val.lessdef_list vargs vargs' →
    ∃ vres' m2',
      sem ge vargs' m1' t vres' m2' ∧
      Val.lessdef vres vres' ∧
      Mem.extends m2 m2' ∧
      Mem.unchanged_on (loc_out_of_bounds m1) m1' m2'

private def extcall_mem_extends_backward_property
    (sem : extcall_sem) : Prop :=
  ∀ ge vargs m1 t vres' m2' m1' vargs',
    sem ge vargs' m1' t vres' m2' →
    Mem.extends m1 m1' →
    Val.lessdef_list vargs vargs' →
    (∃ vres m2,
      sem ge vargs m1 t vres m2 ∧
      Val.lessdef vres vres' ∧
      Mem.extends m2 m2' ∧
      Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
    (∀ t' vres m2, ¬sem ge vargs m1 t' vres m2) ∨
    (¬trace_intact t ∧
      ∃ t' vres1 m21,
        sem ge vargs m1 t' vres1 m21 ∧
        ∃ tl, t' = trace_cut_pterm t ++ tl)

private def extcall_mem_extends_backward_progress_property
    (sem : extcall_sem) : Prop :=
  ∀ ge vargs m1 t vres m2 m1' vargs',
    sem ge vargs m1 t vres m2 →
    Mem.extends m1 m1' →
    Val.lessdef_list vargs vargs' →
    ∃ t' vres' m2', sem ge vargs' m1' t' vres' m2'

private theorem known_builtin_mem_extends (bf : builtin_function) :
    extcall_mem_extends_property (known_builtin_sem bf) := by
  intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT ARGS
  cases CALL
  rename_i SEM
  have ARGS_INJECT : Val.inject_list inject_id vargs vargs' :=
    (val_inject_list_lessdef vargs vargs').1 ARGS
  have RESULT := builtin_function_sem_inject bf inject_id
    vargs vargs' ARGS_INJECT
  unfold val_opt_inject at RESULT
  rw [SEM] at RESULT
  cases TARGET : builtin_function_sem bf vargs' with
  | none => simp only [TARGET] at RESULT
  | some vres' =>
      simp only [TARGET] at RESULT
      exact ⟨vres', m1',
        known_builtin_sem_intro vargs' vres' m1' TARGET,
        (Val.val_inject_id vres vres').1 RESULT,
        MEXT, Mem.unchanged_on_refl _ _⟩

private theorem extcall_annot_mem_extends (text : String)
    (targs : List typ) :
    extcall_mem_extends_property (extcall_annot_sem text targs) := by
  intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT ARGS
  cases CALL
  rename_i eventArgs MATCH
  refine ⟨Vundef, m1', ?_, Val.lessdef_refl _, MEXT,
    Mem.unchanged_on_refl _ _⟩
  exact extcall_annot_sem_intro vargs' m1' eventArgs
    (eventval_list_match_lessdef ge eventArgs targs vargs
      MATCH vargs' ARGS)

private theorem extcall_annot_val_mem_extends (text : String)
    (targ : typ) :
    extcall_mem_extends_property (extcall_annot_val_sem text targ) := by
  intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT ARGS
  cases CALL
  rename_i eventArg MATCH
  cases ARGS with
  | lessdef_list_cons _ varg' _ tail HEAD TAIL =>
      cases TAIL
      refine ⟨varg', m1', ?_, HEAD, MEXT,
        Mem.unchanged_on_refl _ _⟩
      exact extcall_annot_val_sem_intro varg' m1' eventArg
        (eventval_match_lessdef ge eventArg targ vres varg' MATCH HEAD)

private theorem extcall_debug_mem_extends :
    extcall_mem_extends_property extcall_debug_sem := by
  intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT ARGS
  cases CALL
  exact ⟨Vundef, m1', extcall_debug_sem_intro vargs' m1',
    Val.lessdef_refl _, MEXT, Mem.unchanged_on_refl _ _⟩

private theorem Vptrofs_lessdef_eq (n : ptrofs) (v : val)
    (LESS : Val.lessdef (Vptrofs n) v) : v = Vptrofs n := by
  cases HARCH : Archi.ptr64 with
  | false =>
      simp only [Vptrofs, HARCH, Bool.false_eq_true, if_false] at LESS ⊢
      cases LESS
      rfl
  | true =>
      simp only [Vptrofs, HARCH, if_true] at LESS ⊢
      cases LESS
      rfl

private theorem Vnullptr_lessdef_eq (v : val)
    (LESS : Val.lessdef Vnullptr v) : v = Vnullptr := by
  cases HARCH : Archi.ptr64 with
  | false =>
      simp only [Vnullptr, HARCH, Bool.false_eq_true, if_false] at LESS ⊢
      cases LESS
      rfl
  | true =>
      simp only [Vnullptr, HARCH, if_true] at LESS ⊢
      cases LESS
      rfl

private theorem volatile_store_sem_mem_extends (chunk : memory_chunk) :
    extcall_mem_extends_property (volatile_store_sem chunk) := by
  intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT ARGS
  cases CALL
  rename_i b ofs v addr TOPTR STORE
  cases ARGS with
  | lessdef_list_cons _ addr' _ tail ADDR_LESS TAIL_LESS =>
      cases TAIL_LESS with
      | lessdef_list_cons _ v' _ rest VALUE_LESS REST_LESS =>
          cases REST_LESS
          have TARGET_TOPTR := Mem.to_ptr_extends m1 addr addr' m1'
            (Vptr b ofs) MEXT ADDR_LESS TOPTR
          rcases volatile_store_extends ge chunk m1 b ofs v t m2 m1' v'
              STORE MEXT VALUE_LESS with
            ⟨m2', TARGET_STORE, FINAL_EXTENDS, UNCHANGED⟩
          refine ⟨Vundef, m2', ?_, Val.lessdef_refl _,
            FINAL_EXTENDS, UNCHANGED⟩
          exact volatile_store_sem_intro b ofs m1' v' t m2' addr'
            TARGET_TOPTR TARGET_STORE

private theorem extcall_malloc_mem_extends :
    extcall_mem_extends_property extcall_malloc_sem := by
  intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT ARGS
  cases CALL
  rename_i sz allocated b ALLOC STORE
  cases ARGS with
  | lessdef_list_cons _ targetSz _ tail SIZE_LESS TAIL_LESS =>
      cases TAIL_LESS
      have SIZE_EQ : targetSz = Vptrofs sz :=
        Vptrofs_lessdef_eq sz targetSz SIZE_LESS
      subst targetSz
      rcases Mem.alloc_extends m1 m1'
          (-size_chunk Mptr) (Ptrofs.unsigned sz) b allocated
          (-size_chunk Mptr) (Ptrofs.unsigned sz) MEXT ALLOC
          (le_refl _) (le_refl _) with
        ⟨targetAllocated, TARGET_ALLOC, ALLOC_EXTENDS⟩
      rcases Mem.store_within_extends Mptr allocated targetAllocated b
          (-size_chunk Mptr) (Vptrofs sz) m2 (Vptrofs sz)
          ALLOC_EXTENDS STORE (Val.lessdef_refl _) with
        ⟨m2', TARGET_STORE, FINAL_EXTENDS⟩
      refine ⟨Vptr b Ptrofs.zero, m2', ?_, Val.lessdef_refl _,
        FINAL_EXTENDS, ?_⟩
      · exact extcall_malloc_sem_intro sz m1' targetAllocated b m2'
          TARGET_ALLOC TARGET_STORE
      · exact extcall_malloc_unchanged (loc_out_of_bounds m1)
          m1' targetAllocated b m2' sz TARGET_ALLOC TARGET_STORE

private theorem extcall_free_mem_extends :
    extcall_mem_extends_property extcall_free_sem := by
  intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT ARGS
  cases CALL with
  | extcall_free_sem_ptr b lo sz _ _ addr TOPTR LOAD POSITIVE FREE =>
      cases ARGS with
      | lessdef_list_cons _ addr' _ tail ADDR_LESS TAIL_LESS =>
          cases TAIL_LESS
          have TARGET_TOPTR := Mem.to_ptr_extends m1 addr addr' m1'
            (Vptr b lo) MEXT ADDR_LESS TOPTR
          rcases Mem.load_extends Mptr m1 m1' b
              (Ptrofs.unsigned lo - size_chunk Mptr) (Vptrofs sz)
              MEXT LOAD with
            ⟨targetSz, TARGET_LOAD_RAW, SIZE_LESS⟩
          have SIZE_EQ : targetSz = Vptrofs sz :=
            Vptrofs_lessdef_eq sz targetSz SIZE_LESS
          subst targetSz
          rcases Mem.free_parallel_extends m1 m1' b
              (Ptrofs.unsigned lo - size_chunk Mptr)
              (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2 MEXT FREE with
            ⟨m2', TARGET_FREE, FINAL_EXTENDS⟩
          refine ⟨Vundef, m2', ?_, Val.lessdef_refl _,
            FINAL_EXTENDS, ?_⟩
          · exact extcall_free_sem_ptr b lo sz m1' m2' addr'
              TARGET_TOPTR TARGET_LOAD_RAW POSITIVE TARGET_FREE
          · apply Mem.free_unchanged_on (loc_out_of_bounds m1)
              m1' b (Ptrofs.unsigned lo - size_chunk Mptr)
              (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2' TARGET_FREE
            intro i LOWER UPPER OUT_OF_BOUNDS
            apply OUT_OF_BOUNDS
            apply Mem.perm_cur_max
            apply Mem.perm_implies m1 b i Cur Freeable Nonempty
            · exact (Mem.free_range_perm m1 b
                (Ptrofs.unsigned lo - size_chunk Mptr)
                (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2 FREE)
                i LOWER UPPER
            · exact perm_any_N Freeable
  | extcall_free_sem_null _ =>
      cases ARGS with
      | lessdef_list_cons _ targetNull _ tail NULL_LESS TAIL_LESS =>
          cases TAIL_LESS
          have NULL_EQ : targetNull = Vnullptr :=
            Vnullptr_lessdef_eq targetNull NULL_LESS
          subst targetNull
          exact ⟨Vundef, m1', extcall_free_sem_null m1',
            Val.lessdef_refl _, MEXT, Mem.unchanged_on_refl _ _⟩

private theorem extcall_memcpy_mem_extends (sz al : _root_.Int) :
    extcall_mem_extends_property (extcall_memcpy_sem sz al) := by
  intro ge vargs m1 t vres m2 m1' vargs' CALL MEXT ARGS
  cases CALL with
  | extcall_memcpy_sem_intro bdst odst bsrc osrc _ bytes _ addr addr'
      SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED
      DST_ALIGNED DISJOINT LOAD STORE =>
      cases ARGS with
      | lessdef_list_cons _ targetAddr _ tail ADDR_LESS TAIL_LESS =>
          cases TAIL_LESS with
          | lessdef_list_cons _ targetAddr' _ rest ADDR_LESS' REST_LESS =>
              cases REST_LESS
              have TARGET_TOPTR1 := Mem.to_ptr_extends
                m1 addr targetAddr m1' (Vptr bdst odst)
                MEXT ADDR_LESS TOPTR1
              have TARGET_TOPTR2 := Mem.to_ptr_extends
                m1 addr' targetAddr' m1' (Vptr bsrc osrc)
                MEXT ADDR_LESS' TOPTR2
              rcases Mem.loadbytes_extends m1 m1' bsrc
                  (Ptrofs.unsigned osrc) sz bytes MEXT LOAD with
                ⟨bytes2, TARGET_LOAD, BYTES_LESS⟩
              rcases Mem.storebytes_within_extends m1 m1' bdst
                  (Ptrofs.unsigned odst) bytes m2 bytes2
                  MEXT STORE BYTES_LESS with
                ⟨m2', TARGET_STORE, FINAL_EXTENDS⟩
              refine ⟨Vundef, m2', ?_, Val.lessdef_refl _,
                FINAL_EXTENDS, ?_⟩
              · exact extcall_memcpy_sem_intro bdst odst bsrc osrc
                  m1' bytes2 m2' targetAddr targetAddr' SZ
                  TARGET_TOPTR1 TARGET_TOPTR2 ALIGN NONNEG SIZE_ALIGNED
                  SRC_ALIGNED DST_ALIGNED DISJOINT TARGET_LOAD TARGET_STORE
              · apply Mem.storebytes_unchanged_on
                  (loc_out_of_bounds m1) m1' bdst
                  (Ptrofs.unsigned odst) bytes2 m2' TARGET_STORE
                intro i LOWER UPPER OUT_OF_BOUNDS
                apply OUT_OF_BOUNDS
                apply Mem.perm_cur_max
                apply Mem.perm_implies m1 bdst i Cur Writable Nonempty
                · apply Mem.storebytes_range_perm m1 bdst
                    (Ptrofs.unsigned odst) bytes m2 STORE i LOWER
                  have LENGTH : bytes.length = bytes2.length :=
                    BYTES_LESS.length_eq
                  rw [LENGTH]
                  exact UPPER
                · exact perm_any_N Writable
  | extcall_memcpy_sem_zero _ addr addr' SZ =>
      cases ARGS with
      | lessdef_list_cons _ targetAddr _ tail ADDR_LESS TAIL_LESS =>
          cases TAIL_LESS with
          | lessdef_list_cons _ targetAddr' _ rest ADDR_LESS' REST_LESS =>
              cases REST_LESS
              exact ⟨Vundef, m1',
                extcall_memcpy_sem_zero m1' targetAddr targetAddr' SZ,
                Val.lessdef_refl _, MEXT, Mem.unchanged_on_refl _ _⟩

private def extcall_mem_inject_property (sem : extcall_sem) : Prop :=
  ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
    symbols_inject f ge1 ge2 →
    sem ge1 vargs m1 t vres m2 →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    ∃ f' vres' m2',
      sem ge2 vargs' m1' t vres' m2' ∧
      Val.inject f' vres vres' ∧
      Mem.inject f' m2 m2' ∧
      Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
      Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
      inject_incr f f' ∧
      inject_separated f f' m1 m1'

private theorem known_builtin_mem_inject (bf : builtin_function) :
    extcall_mem_inject_property (known_builtin_sem bf) := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALL MEM_INJECT ARGS_INJECT
  cases CALL
  rename_i SEM
  have RESULT := builtin_function_sem_inject bf f vargs vargs' ARGS_INJECT
  unfold val_opt_inject at RESULT
  rw [SEM] at RESULT
  cases TARGET : builtin_function_sem bf vargs' with
  | none => simp only [TARGET] at RESULT
  | some vres' =>
      simp only [TARGET] at RESULT
      exact ⟨f, vres', m1', known_builtin_sem_intro vargs' vres' m1' TARGET,
        RESULT, MEM_INJECT, Mem.unchanged_on_refl _ _,
        Mem.unchanged_on_refl _ _, inject_incr_refl f,
        inject_separated_refl f m1 m1'⟩

private theorem extcall_annot_mem_inject (text : String)
    (targs : List typ) :
    extcall_mem_inject_property (extcall_annot_sem text targs) := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALL MEM_INJECT ARGS_INJECT
  cases CALL
  rename_i args MATCH
  refine ⟨f, Vundef, m1', ?_, Val.val_inject_undef _, MEM_INJECT,
    Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
    inject_incr_refl f, inject_separated_refl f m1 m1'⟩
  exact extcall_annot_sem_intro vargs' m1' args
    (eventval_list_match_inject f ge1 ge2 SYMBOLS args targs vargs
      MATCH vargs' ARGS_INJECT)

private theorem extcall_annot_val_mem_inject (text : String) (targ : typ) :
    extcall_mem_inject_property (extcall_annot_val_sem text targ) := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALL MEM_INJECT ARGS_INJECT
  cases CALL
  rename_i arg MATCH
  cases ARGS_INJECT with
  | inject_list_cons _ varg' _ tail' HEAD TAIL =>
      cases TAIL
      refine ⟨f, varg', m1', ?_, HEAD, MEM_INJECT,
        Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
        inject_incr_refl f, inject_separated_refl f m1 m1'⟩
      exact extcall_annot_val_sem_intro varg' m1' arg
        (eventval_match_inject f ge1 ge2 SYMBOLS arg targ vres varg'
          MATCH HEAD)

private theorem extcall_debug_mem_inject :
    extcall_mem_inject_property extcall_debug_sem := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALL MEM_INJECT ARGS_INJECT
  cases CALL
  exact ⟨f, Vundef, m1', extcall_debug_sem_intro vargs' m1',
    Val.val_inject_undef _, MEM_INJECT, Mem.unchanged_on_refl _ _,
    Mem.unchanged_on_refl _ _, inject_incr_refl f,
    inject_separated_refl f m1 m1'⟩

private theorem Vptrofs_inject_eq (f : meminj) (n : ptrofs) (v : val)
    (INJECT : Val.inject f (Vptrofs n) v) : v = Vptrofs n := by
  cases HARCH : Archi.ptr64 with
  | false =>
      simp only [Vptrofs, HARCH, Bool.false_eq_true, if_false] at INJECT ⊢
      cases INJECT
      rfl
  | true =>
      simp only [Vptrofs, HARCH, if_true] at INJECT ⊢
      cases INJECT
      rfl

private theorem Vnullptr_inject_eq (f : meminj) (v : val)
    (INJECT : Val.inject f Vnullptr v) : v = Vnullptr := by
  cases HARCH : Archi.ptr64 with
  | false =>
      simp only [Vnullptr, HARCH, Bool.false_eq_true, if_false] at INJECT ⊢
      cases INJECT
      rfl
  | true =>
      simp only [Vnullptr, HARCH, if_true] at INJECT ⊢
      cases INJECT
      rfl

private theorem volatile_store_sem_mem_inject (chunk : memory_chunk) :
    extcall_mem_inject_property (volatile_store_sem chunk) := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALL MEM_INJECT ARGS_INJECT
  cases CALL
  rename_i b ofs v addr TOPTR STORE
  cases ARGS_INJECT with
  | inject_list_cons _ addr' _ tail' ADDR_INJECT TAIL_INJECT =>
      cases TAIL_INJECT with
      | inject_list_cons _ v' _ rest' VALUE_INJECT REST_INJECT =>
          cases REST_INJECT
          rcases Mem.to_ptr_inject f m1 m1' MEM_INJECT addr addr'
              ADDR_INJECT (Vptr b ofs) TOPTR with
            ⟨targetPtr, TARGET_TOPTR, PTR_INJECT⟩
          cases PTR_INJECT with
          | inject_ptr _ _ b' ofs' delta MAP OFFSET =>
              rcases volatile_store_inject ge1 ge2 f chunk m1 b ofs v t
                  m2 m1' b' ofs' v' SYMBOLS STORE
                  (Val.inject_ptr b ofs b' ofs' delta MAP OFFSET)
                  VALUE_INJECT MEM_INJECT with
                ⟨m2', TARGET_STORE, FINAL_INJECT, SOURCE_UNCHANGED,
                  TARGET_UNCHANGED⟩
              refine ⟨f, Vundef, m2', ?_, Val.val_inject_undef _,
                FINAL_INJECT, SOURCE_UNCHANGED, TARGET_UNCHANGED,
                inject_incr_refl f, inject_separated_refl f m1 m1'⟩
              exact volatile_store_sem_intro b' ofs' m1' v' t m2' addr'
                TARGET_TOPTR TARGET_STORE

private theorem extcall_malloc_mem_inject :
    extcall_mem_inject_property extcall_malloc_sem := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALL MEM_INJECT ARGS_INJECT
  cases CALL
  rename_i sz allocated b ALLOC STORE
  cases ARGS_INJECT with
  | inject_list_cons _ targetSz _ tail TARGET_SZ_INJECT TAIL_INJECT =>
      cases TAIL_INJECT
      have TARGET_SZ_EQ : targetSz = Vptrofs sz :=
        Vptrofs_inject_eq f sz targetSz TARGET_SZ_INJECT
      subst targetSz
      rcases Mem.alloc_parallel_inject f m1 m1'
          (-size_chunk Mptr) (Ptrofs.unsigned sz) allocated b
          (-size_chunk Mptr) (Ptrofs.unsigned sz) MEM_INJECT ALLOC
          (le_refl _) (le_refl _) with
        ⟨f', targetAllocated, b', TARGET_ALLOC, ALLOC_INJECT, INCR,
          NEW_MAP, OTHER⟩
      have SIZE_INJECT : Val.inject f' (Vptrofs sz) (Vptrofs sz) := by
        unfold Vptrofs
        split <;> constructor
      rcases Mem.store_mapped_inject f' Mptr allocated b
          (-size_chunk Mptr) (Vptrofs sz) m2 targetAllocated b' 0
          (Vptrofs sz) ALLOC_INJECT STORE NEW_MAP SIZE_INJECT with
        ⟨m2', TARGET_STORE_RAW, FINAL_INJECT⟩
      have TARGET_STORE : Mem.store Mptr targetAllocated b'
          (-size_chunk Mptr) (Vptrofs sz) = some m2' := by
        simpa only [_root_.Int.add_zero] using TARGET_STORE_RAW
      have RESULT_INJECT :
          Val.inject f' (Vptr b Ptrofs.zero) (Vptr b' Ptrofs.zero) := by
        apply Val.inject_ptr b Ptrofs.zero b' Ptrofs.zero 0 NEW_MAP
        change Ptrofs.zero = Ptrofs.add Ptrofs.zero Ptrofs.zero
        exact (Ptrofs.add_zero Ptrofs.zero).symm
      have SOURCE_UNCHANGED := extcall_malloc_unchanged
        (loc_unmapped f) m1 allocated b m2 sz ALLOC STORE
      have TARGET_UNCHANGED := extcall_malloc_unchanged
        (loc_out_of_reach f m1) m1' targetAllocated b' m2' sz
        TARGET_ALLOC TARGET_STORE
      have SEPARATED : inject_separated f f' m1 m1' := by
        intro source target delta NONE NEW
        by_cases FRESH_SOURCE : source = b
        · subst source
          have PAIR : (b', (0 : _root_.Int)) = (target, delta) :=
            Option.some.inj (NEW_MAP.symm.trans NEW)
          have TARGET_EQ : b' = target := congrArg Prod.fst PAIR
          have DELTA_EQ : (0 : _root_.Int) = delta := congrArg Prod.snd PAIR
          subst target
          subst delta
          exact ⟨Mem.fresh_block_alloc m1 (-size_chunk Mptr)
              (Ptrofs.unsigned sz) allocated b ALLOC,
            Mem.fresh_block_alloc m1' (-size_chunk Mptr)
              (Ptrofs.unsigned sz) targetAllocated b' TARGET_ALLOC⟩
        · rw [OTHER source FRESH_SOURCE] at NEW
          rw [NONE] at NEW
          contradiction
      refine ⟨f', Vptr b' Ptrofs.zero, m2', ?_, RESULT_INJECT,
        FINAL_INJECT, SOURCE_UNCHANGED, TARGET_UNCHANGED, INCR, SEPARATED⟩
      exact extcall_malloc_sem_intro sz m1' targetAllocated b' m2'
        TARGET_ALLOC TARGET_STORE

private theorem extcall_free_mem_inject :
    extcall_mem_inject_property extcall_free_sem := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALL MEM_INJECT ARGS_INJECT
  cases CALL with
  | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOAD POSITIVE FREE =>
      cases ARGS_INJECT with
      | inject_list_cons _ addr' _ tail ADDR_INJECT TAIL_INJECT =>
          cases TAIL_INJECT
          rcases Mem.to_ptr_inject f m1 m1' MEM_INJECT addr addr'
              ADDR_INJECT (Vptr b lo) TOPTR with
            ⟨targetPtr, TARGET_TOPTR, PTR_INJECT⟩
          cases PTR_INJECT with
          | inject_ptr _ _ b' lo' delta MAP OFFSET =>
              rcases Mem.load_inject f m1 m1' Mptr b
                  (Ptrofs.unsigned lo - size_chunk Mptr) b' delta
                  (Vptrofs sz) MEM_INJECT LOAD MAP with
                ⟨targetSz, TARGET_LOAD_RAW, SIZE_INJECT⟩
              have TARGET_SZ_EQ : targetSz = Vptrofs sz :=
                Vptrofs_inject_eq f sz targetSz SIZE_INJECT
              subst targetSz
              have SOURCE_RANGE := Mem.free_range_perm m1 b
                (Ptrofs.unsigned lo - size_chunk Mptr)
                (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2 FREE
              have SOURCE_AT_LO :
                  Mem.perm m1 b (Ptrofs.unsigned lo) Cur Freeable :=
                SOURCE_RANGE (Ptrofs.unsigned lo)
                  (by have SIZE_POS := size_chunk_pos Mptr; omega)
                  (by omega)
              have SOURCE_NONEMPTY :
                  Mem.perm m1 b (Ptrofs.unsigned lo) Cur Nonempty :=
                Mem.perm_implies m1 b (Ptrofs.unsigned lo) Cur Freeable
                  Nonempty SOURCE_AT_LO (perm_any_N Freeable)
              have ADDRESS := Mem.address_inject f m1 m1' b lo b' delta
                Nonempty MEM_INJECT SOURCE_NONEMPTY MAP
              have TARGET_OFFSET :
                  Ptrofs.unsigned lo' = Ptrofs.unsigned lo + delta := by
                rw [OFFSET]
                exact ADDRESS
              rcases Mem.free_parallel_inject f m1 m1' b
                  (Ptrofs.unsigned lo - size_chunk Mptr)
                  (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2 b' delta
                  MEM_INJECT FREE MAP with
                ⟨m2', TARGET_FREE_RAW, FINAL_INJECT⟩
              have TARGET_LOAD : Mem.load Mptr m1' b'
                  (Ptrofs.unsigned lo' - size_chunk Mptr) =
                    some (Vptrofs sz) := by
                rw [TARGET_OFFSET]
                have LOW_EQ :
                    Ptrofs.unsigned lo + delta - size_chunk Mptr =
                      Ptrofs.unsigned lo - size_chunk Mptr + delta := by
                  omega
                rw [LOW_EQ]
                exact TARGET_LOAD_RAW
              have TARGET_FREE : Mem.free m1' b'
                  (Ptrofs.unsigned lo' - size_chunk Mptr)
                  (Ptrofs.unsigned lo' + Ptrofs.unsigned sz) = some m2' := by
                rw [TARGET_OFFSET]
                have LOW_EQ :
                    Ptrofs.unsigned lo + delta - size_chunk Mptr =
                      Ptrofs.unsigned lo - size_chunk Mptr + delta := by
                  omega
                have HIGH_EQ :
                    Ptrofs.unsigned lo + delta + Ptrofs.unsigned sz =
                      Ptrofs.unsigned lo + Ptrofs.unsigned sz + delta := by
                  omega
                rw [LOW_EQ, HIGH_EQ]
                exact TARGET_FREE_RAW
              have SOURCE_UNCHANGED :
                  Mem.unchanged_on (loc_unmapped f) m1 m2 := by
                apply Mem.free_unchanged_on (loc_unmapped f) m1 b
                  (Ptrofs.unsigned lo - size_chunk Mptr)
                  (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2 FREE
                intro i LOWER UPPER UNMAPPED
                unfold loc_unmapped at UNMAPPED
                rw [MAP] at UNMAPPED
                contradiction
              have TARGET_UNCHANGED :
                  Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' := by
                apply Mem.free_unchanged_on (loc_out_of_reach f m1) m1' b'
                  (Ptrofs.unsigned lo' - size_chunk Mptr)
                  (Ptrofs.unsigned lo' + Ptrofs.unsigned sz) m2' TARGET_FREE
                intro i LOWER UPPER OUT_OF_REACH
                apply OUT_OF_REACH b delta MAP
                apply Mem.perm_cur_max
                apply Mem.perm_implies m1 b (i - delta) Cur Freeable Nonempty
                · exact SOURCE_RANGE (i - delta) (by
                    rw [TARGET_OFFSET] at LOWER
                    omega) (by
                    rw [TARGET_OFFSET] at UPPER
                    omega)
                · exact perm_any_N Freeable
              refine ⟨f, Vundef, m2', ?_, Val.val_inject_undef _,
                FINAL_INJECT, SOURCE_UNCHANGED, TARGET_UNCHANGED,
                inject_incr_refl f, inject_separated_refl f m1 m1'⟩
              exact extcall_free_sem_ptr b' lo' sz m1' m2' addr'
                TARGET_TOPTR TARGET_LOAD POSITIVE TARGET_FREE
  | extcall_free_sem_null m =>
      cases ARGS_INJECT with
      | inject_list_cons _ targetNull _ tail NULL_INJECT TAIL_INJECT =>
          cases TAIL_INJECT
          have TARGET_NULL_EQ : targetNull = Vnullptr :=
            Vnullptr_inject_eq f targetNull NULL_INJECT
          subst targetNull
          exact ⟨f, Vundef, m1', extcall_free_sem_null m1',
            Val.val_inject_undef _, MEM_INJECT, Mem.unchanged_on_refl _ _,
            Mem.unchanged_on_refl _ _, inject_incr_refl f,
            inject_separated_refl f m1 m1'⟩

private theorem extcall_memcpy_mem_inject (sz al : _root_.Int) :
    extcall_mem_inject_property (extcall_memcpy_sem sz al) := by
  intro ge1 ge2 vargs m1 t vres m2 f m1' vargs'
    SYMBOLS CALL MEM_INJECT ARGS_INJECT
  cases CALL with
  | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' addr addr'
      SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
      DISJOINT LOAD STORE =>
      cases ARGS_INJECT with
      | inject_list_cons _ targetAddr _ targetTail ADDR_INJECT TAIL_INJECT =>
          cases TAIL_INJECT with
          | inject_list_cons _ targetAddr' _ rest ADDR_INJECT' REST_INJECT =>
              cases REST_INJECT
              rcases Mem.to_ptr_inject f m1 m1' MEM_INJECT addr targetAddr
                  ADDR_INJECT (Vptr bdst odst) TOPTR1 with
                ⟨targetDstPtr, TARGET_TOPTR1, DST_PTR_INJECT⟩
              rcases Mem.to_ptr_inject f m1 m1' MEM_INJECT addr' targetAddr'
                  ADDR_INJECT' (Vptr bsrc osrc) TOPTR2 with
                ⟨targetSrcPtr, TARGET_TOPTR2, SRC_PTR_INJECT⟩
              cases DST_PTR_INJECT with
              | inject_ptr _ _ bdst' odst' deltaDst MAP_DST OFFSET_DST =>
                cases SRC_PTR_INJECT with
                | inject_ptr _ _ bsrc' osrc' deltaSrc MAP_SRC OFFSET_SRC =>
                  have LENGTH := Mem.loadbytes_length m1 bsrc
                    (Ptrofs.unsigned osrc) sz bytes LOAD
                  have SZ_CONVERT : _root_.Int.ofNat sz.toNat = sz :=
                    Int.toNat_of_nonneg NONNEG
                  have SOURCE_RANGE : Mem.range_perm m1 bsrc
                      (Ptrofs.unsigned osrc)
                      (Ptrofs.unsigned osrc + sz) Cur Nonempty :=
                    Mem.range_perm_implies m1 bsrc (Ptrofs.unsigned osrc)
                      (Ptrofs.unsigned osrc + sz) Cur Readable Nonempty
                      (Mem.loadbytes_range_perm m1 bsrc
                        (Ptrofs.unsigned osrc) sz bytes LOAD)
                      (perm_any_N Readable)
                  have DEST_RANGE : Mem.range_perm m1 bdst
                      (Ptrofs.unsigned odst)
                      (Ptrofs.unsigned odst + sz) Cur Nonempty := by
                    have WRITABLE := Mem.storebytes_range_perm m1 bdst
                      (Ptrofs.unsigned odst) bytes m2 STORE
                    rw [LENGTH, SZ_CONVERT] at WRITABLE
                    exact Mem.range_perm_implies m1 bdst
                      (Ptrofs.unsigned odst) (Ptrofs.unsigned odst + sz)
                      Cur Writable Nonempty WRITABLE (perm_any_N Writable)
                  have SOURCE_START : Mem.perm m1 bsrc
                      (Ptrofs.unsigned osrc) Cur Nonempty :=
                    SOURCE_RANGE (Ptrofs.unsigned osrc) (le_refl _) (by omega)
                  have DEST_START : Mem.perm m1 bdst
                      (Ptrofs.unsigned odst) Cur Nonempty :=
                    DEST_RANGE (Ptrofs.unsigned odst) (le_refl _) (by omega)
                  have SOURCE_ADDRESS := Mem.address_inject f m1 m1' bsrc
                    osrc bsrc' deltaSrc Nonempty MEM_INJECT SOURCE_START MAP_SRC
                  have DEST_ADDRESS := Mem.address_inject f m1 m1' bdst
                    odst bdst' deltaDst Nonempty MEM_INJECT DEST_START MAP_DST
                  have TARGET_SRC_OFFSET : Ptrofs.unsigned osrc' =
                      Ptrofs.unsigned osrc + deltaSrc := by
                    rw [OFFSET_SRC]
                    exact SOURCE_ADDRESS
                  have TARGET_DST_OFFSET : Ptrofs.unsigned odst' =
                      Ptrofs.unsigned odst + deltaDst := by
                    rw [OFFSET_DST]
                    exact DEST_ADDRESS
                  rcases Mem.loadbytes_inject f m1 m1' bsrc
                      (Ptrofs.unsigned osrc) sz bsrc' deltaSrc bytes
                      MEM_INJECT LOAD MAP_SRC with
                    ⟨bytes2, TARGET_LOAD_RAW, BYTES_INJECT⟩
                  rcases Mem.storebytes_mapped_inject f m1 bdst
                      (Ptrofs.unsigned odst) bytes m2 m1' bdst' deltaDst
                      bytes2 MEM_INJECT STORE MAP_DST BYTES_INJECT with
                    ⟨m2', TARGET_STORE_RAW, FINAL_INJECT⟩
                  have TARGET_LOAD : Mem.loadbytes m1' bsrc'
                      (Ptrofs.unsigned osrc') sz = some bytes2 := by
                    rw [TARGET_SRC_OFFSET]
                    exact TARGET_LOAD_RAW
                  have TARGET_STORE : Mem.storebytes m1' bdst'
                      (Ptrofs.unsigned odst') bytes2 = some m2' := by
                    rw [TARGET_DST_OFFSET]
                    exact TARGET_STORE_RAW
                  have TARGET_SRC_ALIGNED : al ∣ Ptrofs.unsigned osrc' := by
                    rw [TARGET_SRC_OFFSET]
                    exact Mem.aligned_area_inject f m1 m1' bsrc
                      (Ptrofs.unsigned osrc) al sz bsrc' deltaSrc MEM_INJECT
                      ALIGN SZ SIZE_ALIGNED SOURCE_RANGE (SRC_ALIGNED SZ) MAP_SRC
                  have TARGET_DST_ALIGNED : al ∣ Ptrofs.unsigned odst' := by
                    rw [TARGET_DST_OFFSET]
                    exact Mem.aligned_area_inject f m1 m1' bdst
                      (Ptrofs.unsigned odst) al sz bdst' deltaDst MEM_INJECT
                      ALIGN SZ SIZE_ALIGNED DEST_RANGE (DST_ALIGNED SZ) MAP_DST
                  have TARGET_DISJOINT : bsrc' ≠ bdst' ∨
                      Ptrofs.unsigned osrc' = Ptrofs.unsigned odst' ∨
                      Ptrofs.unsigned osrc' + sz ≤ Ptrofs.unsigned odst' ∨
                      Ptrofs.unsigned odst' + sz ≤ Ptrofs.unsigned osrc' := by
                    rw [TARGET_SRC_OFFSET, TARGET_DST_OFFSET]
                    exact Mem.disjoint_or_equal_inject f m1 m1'
                      bsrc bsrc' deltaSrc bdst bdst' deltaDst
                      (Ptrofs.unsigned osrc) (Ptrofs.unsigned odst) sz
                      MEM_INJECT MAP_SRC MAP_DST
                      (Mem.range_perm_max m1 bsrc (Ptrofs.unsigned osrc)
                        (Ptrofs.unsigned osrc + sz) Cur Nonempty SOURCE_RANGE)
                      (Mem.range_perm_max m1 bdst (Ptrofs.unsigned odst)
                        (Ptrofs.unsigned odst + sz) Cur Nonempty DEST_RANGE)
                      SZ DISJOINT
                  have SOURCE_UNCHANGED :
                      Mem.unchanged_on (loc_unmapped f) m1 m2 := by
                    apply Mem.storebytes_unchanged_on (loc_unmapped f) m1
                      bdst (Ptrofs.unsigned odst) bytes m2 STORE
                    intro i LOWER UPPER UNMAPPED
                    unfold loc_unmapped at UNMAPPED
                    rw [MAP_DST] at UNMAPPED
                    contradiction
                  have TARGET_UNCHANGED :
                      Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' := by
                    apply Mem.storebytes_unchanged_on (loc_out_of_reach f m1)
                      m1' bdst' (Ptrofs.unsigned odst + deltaDst)
                      bytes2 m2' TARGET_STORE_RAW
                    intro i LOWER UPPER OUT_OF_REACH
                    apply OUT_OF_REACH bdst deltaDst MAP_DST
                    apply Mem.perm_cur_max
                    exact DEST_RANGE (i - deltaDst) (by omega) (by
                      have TARGET_LENGTH := BYTES_INJECT.length_eq
                      rw [← TARGET_LENGTH, LENGTH, SZ_CONVERT] at UPPER
                      omega)
                  refine ⟨f, Vundef, m2', ?_, Val.val_inject_undef _,
                    FINAL_INJECT, SOURCE_UNCHANGED, TARGET_UNCHANGED,
                    inject_incr_refl f, inject_separated_refl f m1 m1'⟩
                  exact extcall_memcpy_sem_intro bdst' odst' bsrc' osrc'
                    m1' bytes2 m2' targetAddr targetAddr' SZ TARGET_TOPTR1
                    TARGET_TOPTR2 ALIGN NONNEG SIZE_ALIGNED
                    (fun _ => TARGET_SRC_ALIGNED)
                    (fun _ => TARGET_DST_ALIGNED) TARGET_DISJOINT
                    TARGET_LOAD TARGET_STORE
  | extcall_memcpy_sem_zero m addr addr' ZERO =>
      cases ARGS_INJECT with
      | inject_list_cons _ targetAddr _ targetTail ADDR_INJECT TAIL_INJECT =>
          cases TAIL_INJECT with
          | inject_list_cons _ targetAddr' _ rest ADDR_INJECT' REST_INJECT =>
              cases REST_INJECT
              refine ⟨f, Vundef, m1', ?_, Val.val_inject_undef _, MEM_INJECT,
                Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
                inject_incr_refl f, inject_separated_refl f m1 m1'⟩
              exact extcall_memcpy_sem_zero m1' targetAddr targetAddr' ZERO

@[rocq_alias external_call_mem_extends]
def external_call_mem_extends (ef : external_function)
    (NOT_EXT : ¬is_external_ef ef) :
    ∀ ge vargs m1 t vres m2 m1' vargs',
      external_call ef ge vargs m1 t vres m2 →
      Mem.extends m1 m1' →
      Val.lessdef_list vargs vargs' →
      ∃ vres' m2',
        external_call ef ge vargs' m1' t vres' m2' ∧
        Val.lessdef vres vres' ∧
        Mem.extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2' := by
  change extcall_mem_extends_property (external_call ef)
  cases ef with
  | EF_external name sg =>
      exact (NOT_EXT trivial).elim
  | EF_builtin name sg =>
      change extcall_mem_extends_property (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP => exact known_builtin_mem_extends bf
      next LOOKUP => simp [is_external_ef, LOOKUP] at NOT_EXT
  | EF_runtime name sg =>
      change extcall_mem_extends_property (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP => exact known_builtin_mem_extends bf
      next LOOKUP => simp [is_external_ef, LOOKUP] at NOT_EXT
  | EF_vload chunk =>
      exact (NOT_EXT trivial).elim
  | EF_vstore chunk =>
      exact volatile_store_sem_mem_extends chunk
  | EF_malloc =>
      exact extcall_malloc_mem_extends
  | EF_free =>
      exact extcall_free_mem_extends
  | EF_memcpy sz al =>
      exact extcall_memcpy_mem_extends sz al
  | EF_annot kind text targs =>
      exact extcall_annot_mem_extends text targs
  | EF_annot_val kind text targ =>
      exact extcall_annot_val_mem_extends text targ
  | EF_inline_asm text sg clobbers =>
      exact (NOT_EXT trivial).elim
  | EF_debug kind text targs =>
      exact extcall_debug_mem_extends
  | EF_capture =>
      exact (NOT_EXT trivial).elim

@[rocq_alias external_call_mem_extends_backward]
def external_call_mem_extends_backward
    (ef : external_function) (IS_EXT : is_external_ef ef) :
    ∀ ge vargs m1 t vres' m2' m1' vargs',
      external_call ef ge vargs' m1' t vres' m2' →
      Mem.extends m1 m1' →
      Val.lessdef_list vargs vargs' →
      (∃ vres m2,
        external_call ef ge vargs m1 t vres m2 ∧
        Val.lessdef vres vres' ∧
        Mem.extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2') ∨
      (∀ t' vres m2,
        ¬external_call ef ge vargs m1 t' vres m2) ∨
      (¬trace_intact t ∧
        ∃ t' vres1 m21,
          external_call ef ge vargs m1 t' vres1 m21 ∧
          ∃ tl, t' = trace_cut_pterm t ++ tl) := by
  change extcall_mem_extends_backward_property (external_call ef)
  cases ef with
  | EF_external name sg =>
      exact (external_functions_properties name sg).ec_mem_extends_backward
  | EF_builtin name sg =>
      change extcall_mem_extends_backward_property
        (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP => simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact (external_functions_properties name sg).ec_mem_extends_backward
  | EF_runtime name sg =>
      change extcall_mem_extends_backward_property
        (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP => simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact (external_functions_properties name sg).ec_mem_extends_backward
  | EF_vload chunk =>
      exact volatile_load_sem_mem_extends_backward chunk
  | EF_vstore chunk =>
      exact IS_EXT.elim
  | EF_malloc =>
      exact IS_EXT.elim
  | EF_free =>
      exact IS_EXT.elim
  | EF_memcpy sz al =>
      exact IS_EXT.elim
  | EF_annot kind text targs =>
      exact IS_EXT.elim
  | EF_annot_val kind text targ =>
      exact IS_EXT.elim
  | EF_inline_asm text sg clobbers =>
      exact (inline_assembly_properties text sg).ec_mem_extends_backward
  | EF_debug kind text targs =>
      exact IS_EXT.elim
  | EF_capture =>
      exact extcall_capture_mem_extends_backward

@[rocq_alias external_call_mem_extends_backward_progress]
def external_call_mem_extends_backward_progress
    (ef : external_function) (IS_EXT : is_external_ef ef) :
    ∀ ge vargs m1 t vres m2 m1' vargs',
      external_call ef ge vargs m1 t vres m2 →
      Mem.extends m1 m1' →
      Val.lessdef_list vargs vargs' →
      ∃ t' vres' m2',
        external_call ef ge vargs' m1' t' vres' m2' := by
  change extcall_mem_extends_backward_progress_property (external_call ef)
  cases ef with
  | EF_external name sg =>
      exact
        (external_functions_properties name sg).ec_mem_extends_backward_progress
  | EF_builtin name sg =>
      change extcall_mem_extends_backward_progress_property
        (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP => simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact
          (external_functions_properties name sg).ec_mem_extends_backward_progress
  | EF_runtime name sg =>
      change extcall_mem_extends_backward_progress_property
        (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP => simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact
          (external_functions_properties name sg).ec_mem_extends_backward_progress
  | EF_vload chunk =>
      exact volatile_load_sem_mem_extends_backward_progress chunk
  | EF_vstore chunk =>
      exact IS_EXT.elim
  | EF_malloc =>
      exact IS_EXT.elim
  | EF_free =>
      exact IS_EXT.elim
  | EF_memcpy sz al =>
      exact IS_EXT.elim
  | EF_annot kind text targs =>
      exact IS_EXT.elim
  | EF_annot_val kind text targ =>
      exact IS_EXT.elim
  | EF_inline_asm text sg clobbers =>
      exact
        (inline_assembly_properties text sg).ec_mem_extends_backward_progress
  | EF_debug kind text targs =>
      exact IS_EXT.elim
  | EF_capture =>
      exact extcall_capture_mem_extends_backward_progress

private def extcall_mem_inject_backward_property
    (sem : extcall_sem) : Prop :=
  ∀ ge1 ge2 vargs m1 t vres' m2' f m1' vargs',
    symbols_inject f ge1 ge2 →
    sem ge2 vargs' m1' t vres' m2' →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    (∃ f' vres m2,
      sem ge1 vargs m1 t vres m2 ∧
      Val.inject f' vres vres' ∧
      Mem.inject f' m2 m2' ∧
      Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
      Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
      inject_incr f f' ∧ inject_separated f f' m1 m1') ∨
    (∀ t' vres m2, ¬sem ge1 vargs m1 t' vres m2) ∨
    (¬trace_intact t ∧
      ∃ t' vres1 m21,
        sem ge1 vargs m1 t' vres1 m21 ∧
        ∃ tl, t' = trace_cut_pterm t ++ tl)

private def extcall_mem_inject_backward_progress_property
    (sem : extcall_sem) : Prop :=
  ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
    symbols_inject f ge1 ge2 →
    sem ge1 vargs m1 t vres m2 →
    Mem.inject f m1 m1' →
    Val.inject_list f vargs vargs' →
    ∃ t'' vres' m2', sem ge2 vargs' m1' t'' vres' m2'

private theorem volatile_load_sem_mem_inject_backward
    (chunk : memory_chunk) :
    extcall_mem_inject_backward_property
      (volatile_load_sem chunk) := by
  intro ge1 ge2 vargs m1 t vres' m2' f m1' vargs'
    SYMBOLS CALLTGT MEM_INJECT ARGS_INJECT
  rcases volatile_load_sem_inject_backward chunk ge1 ge2 vargs m1 t
      vres' m2' f m1' vargs' SYMBOLS CALLTGT MEM_INJECT ARGS_INJECT with
    SUCCESS | FAILURE
  · rcases SUCCESS with ⟨vres, m2, CALLSRC, VALUE_INJECT, FINAL_INJECT⟩
    have SOURCE_MEMORY : m2 = m1 := by
      cases CALLSRC
      rfl
    have TARGET_MEMORY : m2' = m1' := by
      cases CALLTGT
      rfl
    apply Or.inl
    refine ⟨f, vres, m2, CALLSRC, VALUE_INJECT, FINAL_INJECT, ?_, ?_,
      inject_incr_refl f, ?_⟩
    · rw [SOURCE_MEMORY]
      exact Mem.unchanged_on_refl _ _
    · rw [TARGET_MEMORY]
      exact Mem.unchanged_on_refl _ _
    · intro source target delta NONE SOME
      rw [NONE] at SOME
      contradiction
  · exact Or.inr (Or.inl FAILURE)

theorem external_call_mem_inject_gen_backward_aux
    (ef : external_function) (IS_EXT : is_external_ef ef) :
    ∀ ge1 ge2 vargs m1 t vres' m2' f m1' vargs',
      symbols_inject f ge1 ge2 →
      external_call ef ge2 vargs' m1' t vres' m2' →
      Mem.inject f m1 m1' →
      Val.inject_list f vargs vargs' →
      (∃ f' vres m2,
        external_call ef ge1 vargs m1 t vres m2 ∧
        Val.inject f' vres vres' ∧
        Mem.inject f' m2 m2' ∧
        Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
        Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
        inject_incr f f' ∧ inject_separated f f' m1 m1') ∨
      (∀ t' vres m2,
        ¬external_call ef ge1 vargs m1 t' vres m2) ∨
      (¬trace_intact t ∧
        ∃ t' vres1 m21,
          external_call ef ge1 vargs m1 t' vres1 m21 ∧
          ∃ tl, t' = trace_cut_pterm t ++ tl) := by
  change extcall_mem_inject_backward_property (external_call ef)
  cases ef with
  | EF_external name sg =>
      exact (external_functions_properties name sg).ec_mem_inject_backward
  | EF_builtin name sg =>
      change extcall_mem_inject_backward_property
        (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP =>
        simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact (external_functions_properties name sg).ec_mem_inject_backward
  | EF_runtime name sg =>
      change extcall_mem_inject_backward_property
        (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP =>
        simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact (external_functions_properties name sg).ec_mem_inject_backward
  | EF_vload chunk =>
      exact volatile_load_sem_mem_inject_backward chunk
  | EF_vstore chunk =>
      exact IS_EXT.elim
  | EF_malloc =>
      exact IS_EXT.elim
  | EF_free =>
      exact IS_EXT.elim
  | EF_memcpy sz al =>
      exact IS_EXT.elim
  | EF_annot kind text targs =>
      exact IS_EXT.elim
  | EF_annot_val kind text targ =>
      exact IS_EXT.elim
  | EF_inline_asm text sg clobbers =>
      exact (inline_assembly_properties text sg).ec_mem_inject_backward
  | EF_debug kind text targs =>
      exact IS_EXT.elim
  | EF_capture =>
      exact extcall_capture_mem_inject_backward

@[rocq_alias external_call_mem_inject_gen_backward]
def external_call_mem_inject_gen_backward
    (ef : external_function) (IS_EXT : is_external_ef ef) :=
  external_call_mem_inject_gen_backward_aux ef IS_EXT

theorem external_call_mem_inject_gen_backward_progress_aux
    (ef : external_function) (IS_EXT : is_external_ef ef) :
    ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
      symbols_inject f ge1 ge2 →
      external_call ef ge1 vargs m1 t vres m2 →
      Mem.inject f m1 m1' →
      Val.inject_list f vargs vargs' →
      ∃ t'' vres' m2',
        external_call ef ge2 vargs' m1' t'' vres' m2' := by
  change extcall_mem_inject_backward_progress_property (external_call ef)
  cases ef with
  | EF_external name sg =>
      exact (external_functions_properties name sg).ec_mem_inject_backward_progress
  | EF_builtin name sg =>
      change extcall_mem_inject_backward_progress_property
        (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP =>
        simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact
          (external_functions_properties name sg).ec_mem_inject_backward_progress
  | EF_runtime name sg =>
      change extcall_mem_inject_backward_progress_property
        (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP =>
        simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact
          (external_functions_properties name sg).ec_mem_inject_backward_progress
  | EF_vload chunk =>
      exact volatile_load_sem_inject_progress chunk
  | EF_vstore chunk =>
      exact IS_EXT.elim
  | EF_malloc =>
      exact IS_EXT.elim
  | EF_free =>
      exact IS_EXT.elim
  | EF_memcpy sz al =>
      exact IS_EXT.elim
  | EF_annot kind text targs =>
      exact IS_EXT.elim
  | EF_annot_val kind text targ =>
      exact IS_EXT.elim
  | EF_inline_asm text sg clobbers =>
      exact
        (inline_assembly_properties text sg).ec_mem_inject_backward_progress
  | EF_debug kind text targs =>
      exact IS_EXT.elim
  | EF_capture =>
      exact extcall_capture_mem_inject_progress

@[rocq_alias external_call_mem_inject_gen_backward_progress]
def external_call_mem_inject_gen_backward_progress
    (ef : external_function) (IS_EXT : is_external_ef ef) :=
  external_call_mem_inject_gen_backward_progress_aux ef IS_EXT

@[rocq_alias volatile_load_ok]
theorem volatile_load_ok (chunk : memory_chunk) :
    extcall_properties_backward (volatile_load_sem chunk)
      (mkSignature [Tptr] (rettype_of_chunk chunk)) := by
  refine {
    ec_properties_backward_common := volatile_load_common chunk
    ec_mem_extends_backward := volatile_load_sem_mem_extends_backward chunk
    ec_mem_extends_backward_progress :=
      volatile_load_sem_mem_extends_backward_progress chunk
    ec_mem_inject_backward := volatile_load_sem_mem_inject_backward chunk
    ec_mem_inject_backward_progress := volatile_load_sem_inject_progress chunk
    ec_sound := ?_
    ec_concrete_extends_backward := volatile_load_sem_concrete_backward chunk
    ec_concrete_extends_backward_progress :=
      volatile_load_sem_concrete_progress chunk
  }
  intro ge vargs m1 m2 t vres f SELF SYMBOLS CALLSRC MEM ARGS
  cases CALLSRC with
  | volatile_load_sem_intro b ofs m t v addr TOPTR LOAD =>
      cases ARGS with
      | inject_list_cons _ addr' _ tail ADDR_INJECT TAIL_INJECT =>
          cases TAIL_INJECT
          rcases Mem.to_ptr_inject f m1 m1 MEM addr addr ADDR_INJECT
              (Vptr b ofs) TOPTR with
            ⟨ptr', TOPTR', PTR_INJECT⟩
          have PTR_EQ : ptr' = Vptr b ofs :=
            Option.some.inj (TOPTR'.symm.trans TOPTR)
          subst ptr'
          rcases volatile_load_inject ge ge f chunk m1 b ofs t vres b ofs m1
              SYMBOLS LOAD PTR_INJECT MEM with
            ⟨v', LOAD', VALUE_INJECT⟩
          have VALUE_EQ : vres = v' := by
            cases LOAD with
            | volatile_load_vol id ev value VLPERM VOLATILE SYMBOL MATCH =>
                cases LOAD' with
                | volatile_load_vol _ _ value' _ _ _ MATCH' =>
                    exact congrArg (Val.load_result chunk)
                      (eventval_match_determ_1 ge ev (type_of_chunk chunk)
                        value value' MATCH MATCH')
            | volatile_load_nonvol value NONVOLATILE SOURCE_LOAD =>
                cases LOAD' with
                | volatile_load_nonvol value' _ TARGET_LOAD =>
                    exact Option.some.inj (SOURCE_LOAD.symm.trans TARGET_LOAD)
          subst v'
          refine ⟨f, VALUE_INJECT, MEM, Mem.unchanged_on_refl _ _,
            Mem.unchanged_on_refl _ _, inject_incr_refl f, ?_⟩
          intro b1 b2 delta NONE SOME
          rw [NONE] at SOME
          contradiction

@[rocq_alias extcall_capture_ok]
theorem extcall_capture_ok :
    extcall_properties_backward extcall_capture_sem
      (mkSignature [Tptr] (if Archi.ptr64 then Tlong else Tint)) := by
  refine {
    ec_properties_backward_common := extcall_capture_common
    ec_mem_extends_backward := extcall_capture_mem_extends_backward
    ec_mem_extends_backward_progress :=
      extcall_capture_mem_extends_backward_progress
    ec_mem_inject_backward := extcall_capture_mem_inject_backward
    ec_mem_inject_backward_progress := extcall_capture_mem_inject_progress
    ec_sound := ?_
    ec_concrete_extends_backward := extcall_capture_concrete_backward
    ec_concrete_extends_backward_progress := extcall_capture_concrete_progress
  }
  intro ge vargs m1 m2 t vres f SELF SYMBOLS CALLSRC MEM ARGS
  have SEPARATED : inject_separated f f m1 m1 := by
    intro b1 b2 delta NONE SOME
    rw [NONE] at SOME
    contradiction
  cases CALLSRC with
  | extcall_capture_sem_fail b m ofs OOM =>
      exact ⟨f, Val.val_inject_undef Vundef, MEM,
        Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
        inject_incr_refl f, SEPARATED⟩
  | extcall_capture_int PTRSZ m n =>
      exact ⟨f, Val.inject_int n, MEM,
        Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
        inject_incr_refl f, SEPARATED⟩
  | extcall_capture_long PTRSZ m n =>
      exact ⟨f, Val.inject_long n, MEM,
        Mem.unchanged_on_refl _ _, Mem.unchanged_on_refl _ _,
        inject_incr_refl f, SEPARATED⟩
  | extcall_capture_sem_intro b m m' addr ofs v CAPTURE RET =>
      cases ARGS with
      | inject_list_cons _ _ _ _ PTR_INJECT TAIL_INJECT =>
          cases TAIL_INJECT
          cases PTR_INJECT with
          | inject_ptr _ _ _ _ delta MAP OFFSET =>
              have DELTA_ZERO : delta = 0 := (SELF b b delta MAP).2
              subst delta
              have RESULT_INJECT : Val.inject f vres vres := by
                rw [RET]
                split
                · exact Val.inject_long _
                · exact Val.inject_int _
              have FINAL_INJECT : Mem.inject f m2 m2 := by
                cases CAPTURE with
                | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
                    refine {
                      mi_inj := ?_
                      mi_freeblocks := ?_
                      mi_mappedblocks := ?_
                      mi_no_overlap := ?_
                      mi_representable := ?_
                      mi_perm_inv := ?_
                      mi_src_concrete_public := ?_
                      mi_src_concrete_private := ?_
                    }
                    · refine {
                        mi_perm := ?_
                        mi_align := ?_
                        mi_memval := ?_
                      }
                      · intro b1 b2 delta ofs k p MAP' PERM
                        unfold Mem.perm at PERM ⊢
                        rw [← ACCESS] at PERM ⊢
                        exact MEM.mi_inj.mi_perm b1 b2 delta ofs k p
                          MAP' PERM
                      · intro b1 b2 delta chunk ofs p MAP' RANGE
                        apply MEM.mi_inj.mi_align b1 b2 delta chunk ofs p MAP'
                        intro ofs' LO HI
                        have PERM := RANGE ofs' LO HI
                        unfold Mem.perm at PERM ⊢
                        rw [← ACCESS] at PERM
                        exact PERM
                      · intro b1 ofs b2 delta MAP' PERM
                        have SOURCE_PERM :
                            Mem.perm m1 b1 ofs Cur Readable := by
                          unfold Mem.perm at PERM ⊢
                          rw [← ACCESS] at PERM
                          exact PERM
                        have OLD := MEM.mi_inj.mi_memval b1 ofs b2 delta
                          MAP' SOURCE_PERM
                        simpa only [← CONTENTS] using OLD
                    · intro b0 INVALID
                      apply MEM.mi_freeblocks b0
                      intro SOURCE_VALID
                      apply INVALID
                      unfold Mem.valid_block at SOURCE_VALID ⊢
                      rw [← NEXTBLOCK]
                      exact SOURCE_VALID
                    · intro b1 b2 delta MAP'
                      have TARGET_VALID := MEM.mi_mappedblocks b1 b2 delta MAP'
                      unfold Mem.valid_block at TARGET_VALID ⊢
                      rw [← NEXTBLOCK]
                      exact TARGET_VALID
                    · intro b1 b1' delta1 b2 b2' delta2 ofs1 ofs2
                        DIFFERENT MAP1 MAP2 PERM1 PERM2
                      apply MEM.mi_no_overlap b1 b1' delta1 b2 b2' delta2
                        ofs1 ofs2 DIFFERENT MAP1 MAP2
                      · unfold Mem.perm at PERM1 ⊢
                        rw [← ACCESS] at PERM1
                        exact PERM1
                      · unfold Mem.perm at PERM2 ⊢
                        rw [← ACCESS] at PERM2
                        exact PERM2
                    · intro b1 b2 delta ofs MAP' PERM
                      apply MEM.mi_representable b1 b2 delta ofs MAP'
                      rcases PERM with PERM | PERM
                      · left
                        unfold Mem.perm at PERM ⊢
                        rw [← ACCESS] at PERM
                        exact PERM
                      · right
                        unfold Mem.perm at PERM ⊢
                        rw [← ACCESS] at PERM
                        exact PERM
                    · intro b1 ofs b2 delta k p MAP' PERM
                      have OLD_PERM :
                          Mem.perm m1 b2 (ofs + delta) k p := by
                        unfold Mem.perm at PERM ⊢
                        rw [← ACCESS] at PERM
                        exact PERM
                      have OLD := MEM.mi_perm_inv b1 ofs b2 delta k p
                        MAP' OLD_PERM
                      rcases OLD with SOURCE | INVALID
                      · left
                        unfold Mem.perm at SOURCE ⊢
                        rw [← ACCESS]
                        exact SOURCE
                      · right
                        intro SOURCE
                        apply INVALID
                        unfold Mem.perm at SOURCE ⊢
                        rw [← ACCESS] at SOURCE
                        exact SOURCE
                    · intro b1 b2 delta caddr MAP' CONCRETE
                      rcases SELF b1 b2 delta MAP' with ⟨BLOCK, DELTA⟩
                      subst b2
                      subst delta
                      simpa only [_root_.Int.sub_zero] using CONCRETE
                    · intro b0 NONE
                      by_cases SAME_BLOCK : b0 = b
                      · subst b0
                        rw [MAP] at NONE
                        contradiction
                      · cases GET : PTree.get b m1.mem_concrete with
                        | none =>
                            rw [CAPTURED GET,
                              PTree.gso b0 b addr m1.mem_concrete SAME_BLOCK]
                            exact MEM.mi_src_concrete_private b0 NONE
                        | some previous_addr =>
                            rw [← (PREVADDR previous_addr GET).2]
                            exact MEM.mi_src_concrete_private b0 NONE
              exact ⟨f, RESULT_INJECT, FINAL_INJECT,
                Mem.capture_unchanged_on (loc_unmapped f)
                  m1 b addr m2 CAPTURE,
                Mem.capture_unchanged_on (loc_out_of_reach f m1)
                  m1 b addr m2 CAPTURE,
                inject_incr_refl f, SEPARATED⟩

@[rocq_alias external_call_spec_backward]
theorem external_call_spec_backward (ef : external_function)
    (IS_EXT : is_external_ef ef) :
    extcall_properties_backward (external_call ef) (ef_sig ef) := by
  cases ef with
  | EF_external name sg =>
      exact external_functions_properties name sg
  | EF_builtin name sg =>
      change extcall_properties_backward (builtin_or_external_sem name sg) sg
      unfold builtin_or_external_sem
      split
      next bf LOOKUP =>
        simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact external_functions_properties name sg
  | EF_runtime name sg =>
      change extcall_properties_backward (builtin_or_external_sem name sg) sg
      unfold builtin_or_external_sem
      split
      next bf LOOKUP =>
        simp [is_external_ef, LOOKUP] at IS_EXT
      next LOOKUP =>
        exact external_functions_properties name sg
  | EF_vload chunk =>
      exact volatile_load_ok chunk
  | EF_vstore chunk =>
      exact IS_EXT.elim
  | EF_malloc =>
      exact IS_EXT.elim
  | EF_free =>
      exact IS_EXT.elim
  | EF_memcpy sz al =>
      exact IS_EXT.elim
  | EF_annot kind text targs =>
      exact IS_EXT.elim
  | EF_annot_val kind text targ =>
      exact IS_EXT.elim
  | EF_inline_asm text sg clobbers =>
      exact inline_assembly_properties text sg
  | EF_debug kind text targs =>
      exact IS_EXT.elim
  | EF_capture =>
      exact extcall_capture_ok

@[rocq_alias external_call_mem_inject_backward]
theorem external_call_mem_inject_backward
    (ef : external_function) {F V : Type} (ge : Genv.t F V)
    (vargs' : List val) (m1' : mem) (t : trace) (vres' : val)
    (m2' : mem) (f : meminj) (m1 : mem) (vargs : List val)
    (EXT : is_external_ef ef)
    (GENV : meminj_preserves_globals ge f)
    (CALLTGT : external_call ef (Genv.to_senv ge)
      vargs' m1' t vres' m2')
    (MEM_INJECT : Mem.inject f m1 m1')
    (ARGS_INJECT : Val.inject_list f vargs vargs') :
    (∃ f' vres m2,
      external_call ef (Genv.to_senv ge) vargs m1 t vres m2 ∧
      Val.inject f' vres vres' ∧
      Mem.inject f' m2 m2' ∧
      Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
      Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
      inject_incr f f' ∧ inject_separated f f' m1 m1') ∨
    (∀ t' vres m2,
      ¬external_call ef (Genv.to_senv ge) vargs m1 t' vres m2) ∨
    (¬trace_intact t ∧
      ∃ t' vres1 m21,
        external_call ef (Genv.to_senv ge) vargs m1 t' vres1 m21 ∧
        ∃ tl, t' = trace_cut_pterm t ++ tl) := by
  exact external_call_mem_inject_gen_backward ef EXT
    (Genv.to_senv ge) (Genv.to_senv ge) vargs m1 t vres' m2' f
    m1' vargs'
    (meminj_preserves_globals_to_symbols_inject ge f GENV)
    CALLTGT MEM_INJECT ARGS_INJECT

@[rocq_alias external_call_mem_inject_backward_progress]
theorem external_call_mem_inject_backward_progress
    (ef : external_function) {F V : Type} (ge : Genv.t F V)
    (vargs' : List val) (m1' : mem) (t : trace) (vres : val)
    (m2 : mem) (f : meminj) (m1 : mem) (vargs : List val)
    (EXT : is_external_ef ef)
    (GENV : meminj_preserves_globals ge f)
    (CALLSRC : external_call ef (Genv.to_senv ge)
      vargs m1 t vres m2)
    (MEM_INJECT : Mem.inject f m1 m1')
    (ARGS_INJECT : Val.inject_list f vargs vargs') :
    ∃ t' vres' m2',
      external_call ef (Genv.to_senv ge) vargs' m1' t' vres' m2' := by
  exact external_call_mem_inject_gen_backward_progress ef EXT
    (Genv.to_senv ge) (Genv.to_senv ge) vargs m1 t vres m2 f
    m1' vargs'
    (meminj_preserves_globals_to_symbols_inject ge f GENV)
    CALLSRC MEM_INJECT ARGS_INJECT

@[rocq_alias external_call_mem_inject_gen]
def external_call_mem_inject_gen (ef : external_function)
    (NOT_EXT : ¬is_external_ef ef) :
    ∀ ge1 ge2 vargs m1 t vres m2 f m1' vargs',
      symbols_inject f ge1 ge2 →
      external_call ef ge1 vargs m1 t vres m2 →
      Mem.inject f m1 m1' →
      Val.inject_list f vargs vargs' →
      ∃ f' vres' m2',
        external_call ef ge2 vargs' m1' t vres' m2' ∧
        Val.inject f' vres vres' ∧
        Mem.inject f' m2 m2' ∧
        Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
        Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
        inject_incr f f' ∧
        inject_separated f f' m1 m1' := by
  cases ef with
  | EF_external name sg =>
      exact (NOT_EXT trivial).elim
  | EF_builtin name sg =>
      change extcall_mem_inject_property (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP => exact known_builtin_mem_inject bf
      next LOOKUP => simp [is_external_ef, LOOKUP] at NOT_EXT
  | EF_runtime name sg =>
      change extcall_mem_inject_property (builtin_or_external_sem name sg)
      unfold builtin_or_external_sem
      split
      next bf LOOKUP => exact known_builtin_mem_inject bf
      next LOOKUP => simp [is_external_ef, LOOKUP] at NOT_EXT
  | EF_vload chunk =>
      exact (NOT_EXT trivial).elim
  | EF_vstore chunk =>
      exact volatile_store_sem_mem_inject chunk
  | EF_malloc =>
      exact extcall_malloc_mem_inject
  | EF_free =>
      exact extcall_free_mem_inject
  | EF_memcpy sz al =>
      exact extcall_memcpy_mem_inject sz al
  | EF_annot kind text targs =>
      exact extcall_annot_mem_inject text targs
  | EF_annot_val kind text targ =>
      exact extcall_annot_val_mem_inject text targ
  | EF_inline_asm text sg clobbers =>
      exact (NOT_EXT trivial).elim
  | EF_debug kind text targs =>
      exact extcall_debug_mem_inject
  | EF_capture =>
      exact (NOT_EXT trivial).elim

@[rocq_alias determ_properties]
def determ_properties (ef : external_function) : Prop :=
  extcall_properties (external_call ef) (ef_sig ef)

@[rocq_alias external_call_mem_inject]
theorem external_call_mem_inject (ef : external_function) {F V : Type}
    (ge : Genv.t F V) (vargs : List val) (m1 : mem) (t : trace)
    (vres : val) (m2 : mem) (f : meminj) (m1' : mem)
    (vargs' : List val) (DETERM : determ_properties ef)
    (GENV : meminj_preserves_globals ge f)
    (CALL : external_call ef (Genv.to_senv ge) vargs m1 t vres m2)
    (MEM_INJECT : Mem.inject f m1 m1')
    (ARGS_INJECT : Val.inject_list f vargs vargs') :
    ∃ f' vres' m2',
      external_call ef (Genv.to_senv ge) vargs' m1' t vres' m2' ∧
      Val.inject f' vres vres' ∧
      Mem.inject f' m2 m2' ∧
      Mem.unchanged_on (loc_unmapped f) m1 m2 ∧
      Mem.unchanged_on (loc_out_of_reach f m1) m1' m2' ∧
      inject_incr f f' ∧
      inject_separated f f' m1 m1' := by
  exact DETERM.ec_mem_inject (Genv.to_senv ge) (Genv.to_senv ge)
    vargs m1 t vres m2 f m1' vargs'
    (meminj_preserves_globals_to_symbols_inject ge f GENV)
    CALL MEM_INJECT ARGS_INJECT

@[rocq_alias external_call_receptive]
def external_call_receptive (ef : external_function)
    (NOT_EXT : ¬is_external_ef ef) :
    ∀ ge vargs m t1 vres1 m1 t2,
      external_call ef ge vargs m t1 vres1 m1 →
      match_traces ge t1 t2 →
      ∃ vres2 m2, external_call ef ge vargs m t2 vres2 m2 := by
  intro ge vargs m t1 vres1 m1 t2 CALL MATCH
  cases ef with
  | EF_external name sg =>
      exact (NOT_EXT trivial).elim
  | EF_builtin name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          have TRACE : t2 = t1 := by
            simp only [external_call, builtin_or_external_sem, LOOKUP] at CALL
            cases CALL
            cases MATCH
            rfl
          subst t2
          exact ⟨vres1, m1, CALL⟩
  | EF_runtime name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          have TRACE : t2 = t1 := by
            simp only [external_call, builtin_or_external_sem, LOOKUP] at CALL
            cases CALL
            cases MATCH
            rfl
          subst t2
          exact ⟨vres1, m1, CALL⟩
  | EF_vload chunk =>
      exact (NOT_EXT trivial).elim
  | EF_vstore chunk =>
      have TRACE : t2 = t1 := by
        simp only [external_call] at CALL
        cases CALL
        rename_i STORE
        cases STORE <;> cases MATCH <;> rfl
      subst t2
      exact ⟨vres1, m1, CALL⟩
  | EF_malloc =>
      have TRACE : t2 = t1 := by
        simp only [external_call] at CALL
        cases CALL
        cases MATCH
        rfl
      subst t2
      exact ⟨vres1, m1, CALL⟩
  | EF_free =>
      have TRACE : t2 = t1 := by
        simp only [external_call] at CALL
        cases CALL <;> cases MATCH <;> rfl
      subst t2
      exact ⟨vres1, m1, CALL⟩
  | EF_memcpy sz al =>
      have TRACE : t2 = t1 := by
        simp only [external_call] at CALL
        cases CALL <;> cases MATCH <;> rfl
      subst t2
      exact ⟨vres1, m1, CALL⟩
  | EF_annot kind text targs =>
      have TRACE : t2 = t1 := by
        simp only [external_call] at CALL
        cases CALL
        cases MATCH
        rfl
      subst t2
      exact ⟨vres1, m1, CALL⟩
  | EF_annot_val kind text targ =>
      have TRACE : t2 = t1 := by
        simp only [external_call] at CALL
        cases CALL
        cases MATCH
        rfl
      subst t2
      exact ⟨vres1, m1, CALL⟩
  | EF_inline_asm text sg clobbers =>
      exact (NOT_EXT trivial).elim
  | EF_debug kind text targs =>
      have TRACE : t2 = t1 := by
        simp only [external_call] at CALL
        cases CALL
        cases MATCH
        rfl
      subst t2
      exact ⟨vres1, m1, CALL⟩
  | EF_capture =>
      exact (NOT_EXT trivial).elim

@[rocq_alias external_call_determ]
def external_call_determ (ef : external_function)
    (NOT_EXT : ¬is_external_ef ef) :
    ∀ ge vargs m t1 vres1 m1 t2 vres2 m2,
      external_call ef ge vargs m t1 vres1 m1 →
      external_call ef ge vargs m t2 vres2 m2 →
      t1 = t2 ∧ vres1 = vres2 ∧ m1 = m2 := by
  intro ge vargs m t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  cases ef with
  | EF_external name sg =>
      exact (NOT_EXT trivial).elim
  | EF_builtin name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          simp only [external_call, builtin_or_external_sem, LOOKUP]
            at CALL1 CALL2
          exact (known_builtin_concrete bf).determ ge vargs m
            t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_runtime name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          simp only [external_call, builtin_or_external_sem, LOOKUP]
            at CALL1 CALL2
          exact (known_builtin_concrete bf).determ ge vargs m
            t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_vload chunk =>
      exact (NOT_EXT trivial).elim
  | EF_vstore chunk =>
      exact (volatile_store_concrete chunk).determ ge vargs m
        t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_malloc =>
      exact extcall_malloc_concrete.determ ge vargs m
        t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_free =>
      exact extcall_free_concrete.determ ge vargs m
        t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_memcpy sz al =>
      exact (extcall_memcpy_concrete sz al).determ ge vargs m
        t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_annot kind text targs =>
      exact (extcall_annot_concrete text targs).determ ge vargs m
        t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_annot_val kind text targ =>
      exact (extcall_annot_val_concrete text targ).determ ge vargs m
        t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_inline_asm text sg clobbers =>
      exact (NOT_EXT trivial).elim
  | EF_debug kind text targs =>
      exact extcall_debug_concrete.determ ge vargs m
        t1 vres1 m1 t2 vres2 m2 CALL1 CALL2
  | EF_capture =>
      exact (NOT_EXT trivial).elim

@[rocq_alias external_call_trace_length]
theorem external_call_trace_length (ef : external_function)
    (NOT_EXT : ¬is_external_ef ef) :
    ∀ ge vargs m t vres m',
      external_call ef ge vargs m t vres m' → t.length ≤ 1 := by
  intro ge vargs m t vres m' CALL
  cases ef with
  | EF_external name sg =>
      exact (NOT_EXT trivial).elim
  | EF_builtin name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          simp only [external_call, builtin_or_external_sem, LOOKUP] at CALL
          cases CALL
          simp [E0]
  | EF_runtime name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          simp only [external_call, builtin_or_external_sem, LOOKUP] at CALL
          cases CALL
          simp [E0]
  | EF_vload chunk =>
      exact (NOT_EXT trivial).elim
  | EF_vstore chunk =>
      cases CALL
      rename_i STORE
      cases STORE <;> simp [E0]
  | EF_malloc => cases CALL; simp [E0]
  | EF_free => cases CALL <;> simp [E0]
  | EF_memcpy sz al => cases CALL <;> simp [E0]
  | EF_annot kind text targs => cases CALL; simp [E0]
  | EF_annot_val kind text targ => cases CALL; simp [E0]
  | EF_inline_asm text sg clobbers =>
      exact (NOT_EXT trivial).elim
  | EF_debug kind text targs => cases CALL; simp [E0]
  | EF_capture =>
      exact (NOT_EXT trivial).elim

private theorem external_call_concrete_eq (ef : external_function)
    (NOT_EXT : ¬is_external_ef ef) :
    ∀ ge vargs m1 t vres m2,
      external_call ef ge vargs m1 t vres m2 →
        m1.mem_concrete = m2.mem_concrete := by
  intro ge vargs m1 t vres m2 CALL
  cases ef with
  | EF_external name sg => exact (NOT_EXT trivial).elim
  | EF_builtin name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          simp only [external_call, builtin_or_external_sem, LOOKUP] at CALL
          cases CALL
          rfl
  | EF_runtime name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          simp only [external_call, builtin_or_external_sem, LOOKUP] at CALL
          cases CALL
          rfl
  | EF_vload chunk => exact (NOT_EXT trivial).elim
  | EF_vstore chunk =>
      cases CALL
      rename_i b ofs v addr TOPTR STORE
      cases STORE with
      | volatile_store_vol => rfl
      | volatile_store_nonvol =>
          rename_i _ STORE
          exact Mem.concrete_store chunk m1 m2 b
            (Ptrofs.unsigned ofs) v STORE
  | EF_malloc =>
      cases CALL
      rename_i sz m' b ALLOC STORE
      exact (Mem.concrete_alloc m1 (-size_chunk Mptr)
        (Ptrofs.unsigned sz) m' b ALLOC).trans
        (Mem.concrete_store Mptr m' m2 b (-size_chunk Mptr)
          (Vptrofs sz) STORE)
  | EF_free =>
      cases CALL with
      | extcall_free_sem_ptr b lo sz m m' addr TOPTR LOAD POSITIVE FREE =>
          exact Mem.concrete_free m1 b
            (Ptrofs.unsigned lo - size_chunk Mptr)
            (Ptrofs.unsigned lo + Ptrofs.unsigned sz) m2 FREE
      | extcall_free_sem_null => rfl
  | EF_memcpy sz al =>
      cases CALL with
      | extcall_memcpy_sem_intro bdst odst bsrc osrc m bytes m' addr addr'
          SZ TOPTR1 TOPTR2 ALIGN NONNEG SIZE_ALIGNED SRC_ALIGNED DST_ALIGNED
          DISJOINT LOAD STORE =>
          exact Mem.concrete_storebytes m1 bdst (Ptrofs.unsigned odst)
            bytes m2 STORE
      | extcall_memcpy_sem_zero => rfl
  | EF_annot kind text targs => cases CALL; rfl
  | EF_annot_val kind text targ => cases CALL; rfl
  | EF_inline_asm text sg clobbers => exact (NOT_EXT trivial).elim
  | EF_debug kind text targs => cases CALL; rfl
  | EF_capture => exact (NOT_EXT trivial).elim

private theorem external_call_mem_concrete_extends
    (ef : external_function) (NOT_EXT : ¬is_external_ef ef) :
    ∀ ge vargs m1 t vres m2 m1' vargs' gm,
      ge_binded ge m1' gm →
      external_call ef ge vargs m1 t vres m2 →
      concrete_extends m1 m1' →
      val_intptrist m1' vargs vargs' →
      ∃ t' vres' m2',
        tr_rel (ev_rel gm) t t' ∧
        external_call ef ge vargs' m1' t' vres' m2' ∧
        val_intptr m2' vres vres' ∧
        concrete_extends m2 m2' ∧
        Mem.unchanged_on (loc_out_of_bounds m1) m1' m2' := by
  intro ge vargs m1 t vres m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  cases ef with
  | EF_external name sg => exact (NOT_EXT trivial).elim
  | EF_builtin name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          have FORWARD := (known_builtin_concrete bf).forward ge vargs m1
            t vres m2 m1' vargs' gm GEBIND (by
              simpa only [external_call, builtin_or_external_sem, LOOKUP]
                using CALL) CEXT VARGS
          simpa only [external_call, builtin_or_external_sem, LOOKUP]
            using FORWARD
  | EF_runtime name sg =>
      cases LOOKUP : lookup_builtin_function name sg with
      | none => simp [is_external_ef, LOOKUP] at NOT_EXT
      | some bf =>
          have FORWARD := (known_builtin_concrete bf).forward ge vargs m1
            t vres m2 m1' vargs' gm GEBIND (by
              simpa only [external_call, builtin_or_external_sem, LOOKUP]
                using CALL) CEXT VARGS
          simpa only [external_call, builtin_or_external_sem, LOOKUP]
            using FORWARD
  | EF_vload chunk => exact (NOT_EXT trivial).elim
  | EF_vstore chunk =>
      exact (volatile_store_concrete chunk).forward ge vargs m1 t vres m2
        m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_malloc =>
      exact extcall_malloc_concrete.forward ge vargs m1 t vres m2 m1'
        vargs' gm GEBIND CALL CEXT VARGS
  | EF_free =>
      exact extcall_free_concrete.forward ge vargs m1 t vres m2 m1'
        vargs' gm GEBIND CALL CEXT VARGS
  | EF_memcpy sz al =>
      exact (extcall_memcpy_concrete sz al).forward ge vargs m1 t vres m2
        m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_annot kind text targs =>
      exact (extcall_annot_concrete text targs).forward ge vargs m1 t vres m2
        m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_annot_val kind text targ =>
      exact (extcall_annot_val_concrete text targ).forward ge vargs m1 t vres
        m2 m1' vargs' gm GEBIND CALL CEXT VARGS
  | EF_inline_asm text sg clobbers => exact (NOT_EXT trivial).elim
  | EF_debug kind text targs =>
      exact extcall_debug_concrete.forward ge vargs m1 t vres m2 m1'
        vargs' gm GEBIND CALL CEXT VARGS
  | EF_capture => exact (NOT_EXT trivial).elim

@[rocq_alias external_call_spec]
theorem external_call_spec (ef : external_function)
    (NOT_EXT : ¬is_external_ef ef) : determ_properties ef := by
  refine {
    ec_properties_common := external_call_common_spec ef
    ec_trace_length := external_call_trace_length ef NOT_EXT
    ec_mem_extends := external_call_mem_extends ef NOT_EXT
    ec_mem_inject := external_call_mem_inject_gen ef NOT_EXT
    ec_mem_concrete_extends := external_call_mem_concrete_extends ef NOT_EXT
    ec_receptive := external_call_receptive ef NOT_EXT
    ec_determ := external_call_determ ef NOT_EXT
    ec_binds_rev := ?_
  }
  intro ge vargs m1 t vres m2 CALL b caddr BIND
  rw [external_call_concrete_eq ef NOT_EXT ge vargs m1 t vres m2 CALL]
  exact BIND

@[rocq_alias ge_binded_senv_equiv]
theorem ge_binded_senv_equiv (ge tge : Senv.t) (m : mem)
    (gm : ident → Option Int) (SEQ : Senv.equiv ge tge) :
    ge_binded ge m gm ↔ ge_binded tge m gm := by
  rcases SEQ with ⟨SYMBOLS, PUBLIC, VOLATILE⟩
  constructor
  · intro BIND id PUBLIC_TGT b FIND_TGT
    apply BIND id
    · rw [← PUBLIC id]
      exact PUBLIC_TGT
    · rw [← SYMBOLS id]
      exact FIND_TGT
  · intro BIND id PUBLIC_SRC b FIND_SRC
    apply BIND id
    · rw [PUBLIC id]
      exact PUBLIC_SRC
    · rw [SYMBOLS id]
      exact FIND_SRC

attribute [irreducible] Eapp

end ClightPlus
