/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.AST
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # CompCert linking support

Dependency slice of `common/Linking.v` used by ClightPlus program linking.
-/

namespace ClightPlus

@[rocq_alias Linker]
class Linker (A : Type) where
  link : A → A → Option A
  linkorder : A → A → Prop
  linkorder_refl : ∀ x, linkorder x x
  linkorder_trans : ∀ x y z, linkorder x y → linkorder y z → linkorder x z
  link_linkorder : ∀ x y z, link x y = some z →
    linkorder x z ∧ linkorder y z

export Linker (link linkorder linkorder_refl linkorder_trans link_linkorder)

@[rocq_alias link_fundef]
def link_fundef {F : Type} (fd1 fd2 : fundef F) : Option (fundef F) :=
  match fd1, fd2 with
  | Internal _, Internal _ => none
  | External ef1, External ef2 =>
      if ef1 = ef2 then some (External ef1) else none
  | Internal f, External (EF_external _ _) => some (Internal f)
  | Internal _, External _ => none
  | External (EF_external _ _), Internal f => some (Internal f)
  | External _, Internal _ => none

@[rocq_alias linkorder_fundef]
inductive linkorder_fundef {F : Type} : fundef F → fundef F → Prop where
  | linkorder_fundef_refl (fd : fundef F) : linkorder_fundef fd fd
  | linkorder_fundef_ext_int (f : F) (id : String) (sg : signature) :
      linkorder_fundef (External (EF_external id sg)) (Internal f)

export linkorder_fundef (linkorder_fundef_refl linkorder_fundef_ext_int)

@[rocq_alias Linker_fundef]
def Linker_fundef (F : Type) : Linker (fundef F) where
  link := link_fundef
  linkorder := linkorder_fundef
  linkorder_refl := linkorder_fundef_refl
  linkorder_trans := by
    intro x y z Hxy Hyz
    cases Hxy <;> cases Hyz <;> constructor
  link_linkorder := by
    intro x y z H
    cases x with
    | Internal f1 =>
        cases y with
        | Internal f2 => simp [link_fundef] at H
        | External ef =>
            cases ef <;> simp [link_fundef] at H
            case EF_external id sg =>
              subst z
              exact ⟨linkorder_fundef_refl _,
                linkorder_fundef_ext_int f1 id sg⟩
    | External ef1 =>
        cases y with
        | Internal f2 =>
            cases ef1 <;> simp [link_fundef] at H
            case EF_external id sg =>
              subst z
              exact ⟨linkorder_fundef_ext_int f2 id sg,
                linkorder_fundef_refl _⟩
        | External ef2 =>
            by_cases h : ef1 = ef2
            · subst ef2
              simp [link_fundef] at H
              subst z
              exact ⟨linkorder_fundef_refl _, linkorder_fundef_refl _⟩
            · simp [link_fundef, h] at H

attribute [instance] Linker_fundef

@[rocq_alias init_class]
inductive init_class : List init_data → Type where
  | Init_extern : init_class []
  | Init_common (sz : _root_.Int) : init_class [Init_space sz]
  | Init_definitive (il : List init_data) : init_class il

export init_class (Init_extern Init_common Init_definitive)

@[rocq_alias classify_init]
def classify_init (i : List init_data) : init_class i :=
  match i with
  | [] => Init_extern
  | [Init_space sz] => Init_common sz
  | i => Init_definitive i

@[rocq_alias link_varinit]
def link_varinit (i1 i2 : List init_data) : Option (List init_data) :=
  match classify_init i1, classify_init i2 with
  | Init_extern, _ => some i2
  | _, Init_extern => some i1
  | Init_common sz1, _ =>
      if sz1 = init_data_list_size i2 then some i2 else none
  | _, Init_common sz2 =>
      if sz2 = init_data_list_size i1 then some i1 else none
  | _, _ => none

@[rocq_alias linkorder_varinit]
inductive linkorder_varinit : List init_data → List init_data → Prop where
  | linkorder_varinit_refl (il : List init_data) :
      linkorder_varinit il il
  | linkorder_varinit_extern (il : List init_data) :
      linkorder_varinit [] il
  | linkorder_varinit_common (sz : _root_.Int) (il : List init_data)
      (Hnonempty : il ≠ []) (Hsize : init_data_list_size il = sz) :
      linkorder_varinit [Init_space sz] il

export linkorder_varinit
  (linkorder_varinit_refl linkorder_varinit_extern linkorder_varinit_common)

@[rocq_alias Linker_varinit]
def Linker_varinit : Linker (List init_data) where
  link := link_varinit
  linkorder := linkorder_varinit
  linkorder_refl := linkorder_varinit_refl
  linkorder_trans := by
    intro x y z Hxy Hyz
    cases Hxy with
    | linkorder_varinit_refl => exact Hyz
    | linkorder_varinit_extern => exact linkorder_varinit_extern _
    | linkorder_varinit_common sz y Hnonempty Hsize =>
        cases Hyz with
        | linkorder_varinit_refl =>
            exact linkorder_varinit_common sz y Hnonempty Hsize
        | linkorder_varinit_extern => exact (Hnonempty rfl).elim
        | linkorder_varinit_common sz' z Hnonempty' Hsize' =>
            apply linkorder_varinit_common sz z Hnonempty'
            have Hpos := init_data_list_size_pos z
            rw [Hsize'] at Hpos
            simp [init_data_list_size, init_data_size] at Hsize
            omega
  link_linkorder := by
    intro x y z H
    cases Cx : classify_init x <;> cases Cy : classify_init y <;>
      simp [link_varinit, Cx, Cy] at H
    case Init_extern.Init_extern =>
      subst z
      exact ⟨linkorder_varinit_refl _, linkorder_varinit_refl _⟩
    case Init_extern.Init_common =>
      subst z
      exact ⟨linkorder_varinit_extern _, linkorder_varinit_refl _⟩
    case Init_extern.Init_definitive =>
      subst z
      exact ⟨linkorder_varinit_extern _, linkorder_varinit_refl _⟩
    case Init_common.Init_extern =>
      subst z
      exact ⟨linkorder_varinit_refl _, linkorder_varinit_extern _⟩
    case Init_definitive.Init_extern =>
      subst z
      exact ⟨linkorder_varinit_refl _, linkorder_varinit_extern _⟩
    case Init_common.Init_common sz1 sz2 =>
      rcases H with ⟨Hsize, rfl⟩
      exact ⟨linkorder_varinit_common sz1 _ (by simp) Hsize.symm,
        linkorder_varinit_refl _⟩
    case Init_common.Init_definitive =>
      rcases H with ⟨Hsize, rfl⟩
      constructor
      · apply linkorder_varinit_common
        · intro Hy
          subst_vars
          simp [classify_init] at Cy
        · exact Hsize.symm
      · exact linkorder_varinit_refl _
    case Init_definitive.Init_common =>
      rcases H with ⟨Hsize, rfl⟩
      constructor
      · exact linkorder_varinit_refl _
      · apply linkorder_varinit_common
        · intro Hx
          subst_vars
          simp [classify_init] at Cx
        · exact Hsize.symm

attribute [instance] Linker_varinit

@[rocq_alias link_vardef]
def link_vardef {V : Type} [Linker V]
    (v1 v2 : globvar V) : Option (globvar V) :=
  match link v1.gvar_info v2.gvar_info with
  | none => none
  | some info =>
      match link v1.gvar_init v2.gvar_init with
      | none => none
      | some init =>
          if v1.gvar_readonly = v2.gvar_readonly ∧
              v1.gvar_volatile = v2.gvar_volatile then
            some
              { gvar_info := info
                gvar_init := init
                gvar_readonly := v1.gvar_readonly
                gvar_volatile := v1.gvar_volatile }
          else none

@[rocq_alias linkorder_vardef]
inductive linkorder_vardef {V : Type} [Linker V] :
    globvar V → globvar V → Prop where
  | linkorder_vardef_intro (info1 info2 : V)
      (i1 i2 : List init_data) (ro vo : Bool)
      (Hinfo : linkorder info1 info2)
      (Hinit : linkorder i1 i2) :
      linkorder_vardef
        ⟨info1, i1, ro, vo⟩ ⟨info2, i2, ro, vo⟩

export linkorder_vardef (linkorder_vardef_intro)

@[rocq_alias Linker_vardef]
def Linker_vardef (V : Type) [Linker V] : Linker (globvar V) where
  link := link_vardef
  linkorder := linkorder_vardef
  linkorder_refl := by
    rintro ⟨info, init, ro, vo⟩
    exact linkorder_vardef_intro info info init init ro vo
      (linkorder_refl _) (linkorder_refl _)
  linkorder_trans := by
    intro x y z Hxy Hyz
    cases Hxy
    cases Hyz
    exact linkorder_vardef_intro _ _ _ _ _ _
      (linkorder_trans _ _ _ ‹_› ‹_›)
      (linkorder_trans _ _ _ ‹_› ‹_›)
  link_linkorder := by
    rintro ⟨info1, init1, ro1, vo1⟩ ⟨info2, init2, ro2, vo2⟩ z H
    cases Hinfo : link info1 info2 with
    | none => simp [link_vardef, Hinfo] at H
    | some info =>
        cases Hinit : link init1 init2 with
        | none => simp [link_vardef, Hinfo, Hinit] at H
        | some init =>
            by_cases Hro : ro1 = ro2
            · subst ro2
              by_cases Hvo : vo1 = vo2
              · subst vo2
                simp [link_vardef, Hinfo, Hinit] at H
                subst z
                have HI := link_linkorder info1 info2 info Hinfo
                have HL := link_linkorder init1 init2 init Hinit
                exact ⟨linkorder_vardef_intro _ _ _ _ _ _ HI.1 HL.1,
                  linkorder_vardef_intro _ _ _ _ _ _ HI.2 HL.2⟩
              · simp [link_vardef, Hinfo, Hinit, Hvo] at H
            · simp [link_vardef, Hinfo, Hinit, Hro] at H

attribute [instance] Linker_vardef

@[rocq_alias Linker_unit]
def Linker_unit : Linker Unit where
  link := fun _ _ => some ()
  linkorder := fun _ _ => True
  linkorder_refl := by simp
  linkorder_trans := by simp
  link_linkorder := by simp

attribute [instance] Linker_unit

@[rocq_alias link_def]
def link_def {F V : Type} [Linker F] [Linker V]
    (gd1 gd2 : globdef F V) : Option (globdef F V) :=
  match gd1, gd2 with
  | Gfun f1, Gfun f2 => (link f1 f2).map Gfun
  | Gvar v1, Gvar v2 => (link v1 v2).map Gvar
  | _, _ => none

@[rocq_alias linkorder_def]
inductive linkorder_def {F V : Type} [Linker F] [Linker V] :
    globdef F V → globdef F V → Prop where
  | linkorder_def_fun (fd1 fd2 : F) (H : linkorder fd1 fd2) :
      linkorder_def (Gfun fd1) (Gfun fd2)
  | linkorder_def_var (v1 v2 : globvar V) (H : linkorder v1 v2) :
      linkorder_def (Gvar v1) (Gvar v2)

export linkorder_def (linkorder_def_fun linkorder_def_var)

@[rocq_alias Linker_def]
def Linker_def (F V : Type) [Linker F] [Linker V] :
    Linker (globdef F V) where
  link := link_def
  linkorder := linkorder_def
  linkorder_refl := by
    intro x
    cases x with
    | Gfun f => exact linkorder_def_fun f f (linkorder_refl _)
    | Gvar v => exact linkorder_def_var v v (linkorder_refl _)
  linkorder_trans := by
    intro x y z Hxy Hyz
    cases Hxy <;> cases Hyz
    · exact linkorder_def_fun _ _ (linkorder_trans _ _ _ ‹_› ‹_›)
    · exact linkorder_def_var _ _ (linkorder_trans _ _ _ ‹_› ‹_›)
  link_linkorder := by
    intro x y z H
    cases x with
    | Gfun f1 =>
        cases y with
        | Gvar v2 => simp [link_def] at H
        | Gfun f2 =>
            cases Hlink : link f1 f2 with
            | none => simp [link_def, Hlink] at H
            | some f =>
                simp [link_def, Hlink] at H
                subst z
                have HL := link_linkorder f1 f2 f Hlink
                exact ⟨linkorder_def_fun _ _ HL.1,
                  linkorder_def_fun _ _ HL.2⟩
    | Gvar v1 =>
        cases y with
        | Gfun f2 => simp [link_def] at H
        | Gvar v2 =>
            cases Hlink : link v1 v2 with
            | none => simp [link_def, Hlink] at H
            | some v =>
                simp [link_def, Hlink] at H
                subst z
                have HL := link_linkorder v1 v2 v Hlink
                exact ⟨linkorder_def_var _ _ HL.1,
                  linkorder_def_var _ _ HL.2⟩

attribute [instance] Linker_def

section LinkerProg

variable {F V : Type} [Linker F] [Linker V]

@[rocq_alias link_prog_check]
def link_prog_check (p1 p2 : program F V) (x : ident)
    (gd1 : globdef F V) : Bool :=
  match PTree.get x (prog_defmap p2) with
  | none => true
  | some gd2 =>
      decide (x ∈ p1.prog_public) &&
      decide (x ∈ p2.prog_public) &&
      match link gd1 gd2 with
      | some _ => true
      | none => false

@[rocq_alias link_prog_merge]
def link_prog_merge (o1 o2 : Option (globdef F V)) :
    Option (globdef F V) :=
  match o1, o2 with
  | none, _ => o2
  | _, none => o1
  | some gd1, some gd2 => link gd1 gd2

@[rocq_alias link_prog]
def link_prog (p1 p2 : program F V) : Option (program F V) :=
  if p1.prog_main = p2.prog_main ∧
      PTree_Properties.for_all (prog_defmap p1)
        (link_prog_check p1 p2) then
    some
      { prog_main := p1.prog_main
        prog_public := p1.prog_public ++ p2.prog_public
        prog_defs := PTree.elements
          (PTree.combine link_prog_merge (prog_defmap p1) (prog_defmap p2)) }
  else none

@[rocq_alias link_prog_inv]
theorem link_prog_inv (p1 p2 p : program F V)
    (H : link_prog p1 p2 = some p) :
    p1.prog_main = p2.prog_main ∧
    (∀ id gd1 gd2,
      PTree.get id (prog_defmap p1) = some gd1 →
      PTree.get id (prog_defmap p2) = some gd2 →
      id ∈ p1.prog_public ∧ id ∈ p2.prog_public ∧
        ∃ gd, link gd1 gd2 = some gd) ∧
    p =
      { prog_main := p1.prog_main
        prog_public := p1.prog_public ++ p2.prog_public
        prog_defs := PTree.elements
          (PTree.combine link_prog_merge (prog_defmap p1) (prog_defmap p2)) } := by
  unfold link_prog at H
  split at H
  · rename_i HC
    rcases HC with ⟨Hmain, Hall⟩
    refine ⟨Hmain, ?_, Option.some.inj H |>.symm⟩
    intro id gd1 gd2 Hget1 Hget2
    have HC := (PTree_Properties.for_all_correct
      (prog_defmap p1) (link_prog_check p1 p2)).mp Hall id gd1 Hget1
    unfold link_prog_check at HC
    rw [Hget2] at HC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at HC
    rcases HC with ⟨⟨Hpub1, Hpub2⟩, HC⟩
    have Hne : link gd1 gd2 ≠ none := by
      intro Hnone
      simp [Hnone] at HC
    obtain ⟨gd, Hlink⟩ := Option.ne_none_iff_exists.mp Hne
    exact ⟨Hpub1, Hpub2, gd, Hlink.symm⟩
  · simp at H

@[rocq_alias link_prog_succeeds]
theorem link_prog_succeeds (p1 p2 : program F V)
    (MAIN : p1.prog_main = p2.prog_main)
    (DEFS : ∀ id gd1 gd2,
      PTree.get id (prog_defmap p1) = some gd1 →
      PTree.get id (prog_defmap p2) = some gd2 →
      id ∈ p1.prog_public ∧ id ∈ p2.prog_public ∧
        link gd1 gd2 ≠ none) :
    link_prog p1 p2 =
      some
        { prog_main := p1.prog_main
          prog_public := p1.prog_public ++ p2.prog_public
          prog_defs := PTree.elements
            (PTree.combine link_prog_merge
              (prog_defmap p1) (prog_defmap p2)) } := by
  unfold link_prog
  rw [if_pos]
  refine ⟨MAIN, ?_⟩
  apply (PTree_Properties.for_all_correct
    (prog_defmap p1) (link_prog_check p1 p2)).mpr
  intro id gd1 GET1
  unfold link_prog_check
  cases GET2 : PTree.get id (prog_defmap p2) with
  | none => rfl
  | some gd2 =>
      rcases DEFS id gd1 gd2 GET1 GET2 with
        ⟨PUBLIC1, PUBLIC2, LINK⟩
      simp only [GET2, decide_eq_true_eq, PUBLIC1, PUBLIC2,
        Bool.true_and]
      cases Hgd : link gd1 gd2 with
      | none => exact (LINK Hgd).elim
      | some gd => rfl

@[rocq_alias prog_defmap_elements]
theorem prog_defmap_elements (m : PTree.t (globdef F V))
    (pub : List ident) (mn x : ident) :
    PTree.get x (prog_defmap
      ({ prog_defs := PTree.elements m
         prog_public := pub
         prog_main := mn } : program F V)) = PTree.get x m := by
  exact PTree_Properties.of_list_elements m x

end LinkerProg

@[rocq_alias Linker_prog]
def Linker_prog (F V : Type) [Linker F] [Linker V] :
    Linker (program F V) where
  link := link_prog
  linkorder := fun p1 p2 =>
    p1.prog_main = p2.prog_main ∧
    List.Subset p1.prog_public p2.prog_public ∧
    ∀ id gd1,
      PTree.get id (prog_defmap p1) = some gd1 →
      ∃ gd2,
        PTree.get id (prog_defmap p2) = some gd2 ∧
        linkorder gd1 gd2 ∧
        (id ∉ p2.prog_public → gd2 = gd1)
  linkorder_refl := by
    intro p
    refine ⟨rfl, fun _ h => h, ?_⟩
    intro id gd Hget
    exact ⟨gd, Hget, linkorder_refl _, fun _ => rfl⟩
  linkorder_trans := by
    intro p1 p2 p3 H12 H23
    rcases H12 with ⟨Hmain12, Hpub12, Hdefs12⟩
    rcases H23 with ⟨Hmain23, Hpub23, Hdefs23⟩
    refine ⟨Hmain12.trans Hmain23,
      fun _ Hin => Hpub23 (Hpub12 Hin), ?_⟩
    intro id gd1 Hget1
    obtain ⟨gd2, Hget2, Hord12, Hstatic12⟩ := Hdefs12 id gd1 Hget1
    obtain ⟨gd3, Hget3, Hord23, Hstatic23⟩ := Hdefs23 id gd2 Hget2
    refine ⟨gd3, Hget3, linkorder_trans _ _ _ Hord12 Hord23, ?_⟩
    intro Hnot3
    calc
      gd3 = gd2 := Hstatic23 Hnot3
      _ = gd1 := Hstatic12 (fun Hin2 => Hnot3 (Hpub23 Hin2))
  link_linkorder := by
    intro p1 p2 p Hlink
    rcases link_prog_inv p1 p2 p Hlink with ⟨Hmain, Hboth, rfl⟩
    constructor
    · refine ⟨rfl, (fun id Hin => List.mem_append_left _ Hin), ?_⟩
      intro id gd1 Hget1
      cases Hget2 : PTree.get id (prog_defmap p2) with
      | none =>
          refine ⟨gd1, ?_, linkorder_refl _, fun _ => rfl⟩
          rw [prog_defmap_elements,
            PTree.gcombine link_prog_merge (by rfl), Hget1, Hget2]
          rfl
      | some gd2 =>
          obtain ⟨Hpub1, Hpub2, gd, Hgd⟩ :=
            Hboth id gd1 gd2 Hget1 Hget2
          refine ⟨gd, ?_, (link_linkorder gd1 gd2 gd Hgd).1, ?_⟩
          · rw [prog_defmap_elements,
              PTree.gcombine link_prog_merge (by rfl), Hget1, Hget2]
            exact Hgd
          · intro Hnot
            exact (Hnot (List.mem_append_left _ Hpub1)).elim
    · refine ⟨Hmain.symm, (fun id Hin => List.mem_append_right _ Hin), ?_⟩
      intro id gd2 Hget2
      cases Hget1 : PTree.get id (prog_defmap p1) with
      | none =>
          refine ⟨gd2, ?_, linkorder_refl _, fun _ => rfl⟩
          rw [prog_defmap_elements,
            PTree.gcombine link_prog_merge (by rfl), Hget1, Hget2]
          rfl
      | some gd1 =>
          obtain ⟨Hpub1, Hpub2, gd, Hgd⟩ :=
            Hboth id gd1 gd2 Hget1 Hget2
          refine ⟨gd, ?_, (link_linkorder gd1 gd2 gd Hgd).2, ?_⟩
          · rw [prog_defmap_elements,
              PTree.gcombine link_prog_merge (by rfl), Hget1, Hget2]
            exact Hgd
          · intro Hnot
            exact (Hnot (List.mem_append_right _ Hpub2)).elim

attribute [instance] Linker_prog

@[rocq_alias prog_defmap_linkorder]
theorem prog_defmap_linkorder {F V : Type} [Linker F] [Linker V]
    (p1 p2 : program F V) (id : ident) (gd1 : globdef F V)
    (ORDER : linkorder p1 p2)
    (GET : PTree.get id (prog_defmap p1) = some gd1) :
    ∃ gd2, PTree.get id (prog_defmap p2) = some gd2 ∧
      linkorder gd1 gd2 := by
  rcases ORDER with ⟨_MAIN, _PUBLIC, DEFS⟩
  rcases DEFS id gd1 GET with ⟨gd2, GET2, ORDER2, _STATIC⟩
  exact ⟨gd2, GET2, ORDER2⟩

/-! ## Matching between two programs -/

section MATCH_PROGRAM_GENERIC

variable {C F1 V1 F2 V2 : Type}
variable [Linker C] [Linker F1] [Linker V1]
variable (match_fundef : C → F1 → F2 → Prop)
variable (match_varinfo : V1 → V2 → Prop)

@[rocq_alias match_globvar]
inductive match_globvar : globvar V1 → globvar V2 → Prop where
  | match_globvar_intro (i1 : V1) (i2 : V2)
      (init : List init_data) (ro vo : Bool)
      (MATCH : match_varinfo i1 i2) :
      match_globvar
        (mkglobvar i1 init ro vo) (mkglobvar i2 init ro vo)

@[rocq_alias match_globdef]
inductive match_globdef (ctx : C) :
    globdef F1 V1 → globdef F2 V2 → Prop where
  | match_globdef_fun (ctx' : C) (f1 : F1) (f2 : F2)
      (ORDER : linkorder ctx' ctx)
      (MATCH : match_fundef ctx' f1 f2) :
      match_globdef ctx (Gfun f1) (Gfun f2)
  | match_globdef_var (v1 : globvar V1) (v2 : globvar V2)
      (MATCH : match_globvar match_varinfo v1 v2) :
      match_globdef ctx (Gvar v1) (Gvar v2)

@[rocq_alias match_ident_globdef]
def match_ident_globdef (ctx : C)
    (ig1 : ident × globdef F1 V1) (ig2 : ident × globdef F2 V2) : Prop :=
  ig1.1 = ig2.1 ∧ match_globdef match_fundef match_varinfo ctx ig1.2 ig2.2

@[rocq_alias match_program_gen]
def match_program_gen (ctx : C) (p1 : program F1 V1)
    (p2 : program F2 V2) : Prop :=
  List.Forall₂ (match_ident_globdef match_fundef match_varinfo ctx)
      p1.prog_defs p2.prog_defs ∧
    p2.prog_main = p1.prog_main ∧
    p2.prog_public = p1.prog_public

@[rocq_alias match_program_defmap]
theorem match_program_defmap (ctx : C) (p1 : program F1 V1)
    (p2 : program F2 V2)
    (MATCH : match_program_gen match_fundef match_varinfo ctx p1 p2)
    (id : ident) :
    option_rel (match_globdef match_fundef match_varinfo ctx)
      (PTree.get id (prog_defmap p1)) (PTree.get id (prog_defmap p2)) := by
  exact PTree_Properties.of_list_related
    (match_globdef match_fundef match_varinfo ctx) id
    p1.prog_defs p2.prog_defs MATCH.1

@[rocq_alias match_program_gen_main]
theorem match_program_gen_main (ctx : C) (p1 : program F1 V1)
    (p2 : program F2 V2)
    (MATCH : match_program_gen match_fundef match_varinfo ctx p1 p2) :
    p2.prog_main = p1.prog_main := MATCH.2.1

@[rocq_alias match_program_public]
theorem match_program_public (ctx : C) (p1 : program F1 V1)
    (p2 : program F2 V2)
    (MATCH : match_program_gen match_fundef match_varinfo ctx p1 p2) :
    p2.prog_public = p1.prog_public := MATCH.2.2

end MATCH_PROGRAM_GENERIC

@[rocq_alias match_program]
def match_program {F1 V1 F2 V2 : Type} [Linker F1] [Linker V1]
    (match_fundef : program F1 V1 → F1 → F2 → Prop)
    (match_varinfo : V1 → V2 → Prop)
    (p1 : program F1 V1) (p2 : program F2 V2) : Prop :=
  match_program_gen match_fundef match_varinfo p1 p1 p2

@[rocq_alias match_program_main]
theorem match_program_main {F1 V1 F2 V2 : Type} [Linker F1] [Linker V1]
    {match_fundef : program F1 V1 → F1 → F2 → Prop}
    {match_varinfo : V1 → V2 → Prop}
    {p1 : program F1 V1} {p2 : program F2 V2}
    (MATCH : match_program match_fundef match_varinfo p1 p2) :
    p2.prog_main = p1.prog_main := MATCH.2.1

@[rocq_alias match_transform_partial_program2]
theorem match_transform_partial_program2
    {C F1 V1 F2 V2 : Type} [Linker C] [Linker F1] [Linker V1]
    (match_fundef : C → F1 → F2 → Prop)
    (match_varinfo : V1 → V2 → Prop)
    (transf_fun : ident → F1 → Errors.res F2)
    (transf_var : ident → V1 → Errors.res V2)
    (ctx : C) (p : program F1 V1) (tp : program F2 V2)
    (TRANSF : transform_partial_program2 transf_fun transf_var p = Errors.OK tp)
    (FUN : ∀ i f tf, transf_fun i f = Errors.OK tf →
      match_fundef ctx f tf)
    (VAR : ∀ i v tv, transf_var i v = Errors.OK tv →
      match_varinfo v tv) :
    match_program_gen match_fundef match_varinfo ctx p tp := by
  have DEFS : ∀ (l : List (ident × globdef F1 V1))
      (tl : List (ident × globdef F2 V2)),
      transf_globdefs transf_fun transf_var l = Errors.OK tl →
      List.Forall₂ (match_ident_globdef match_fundef match_varinfo ctx) l tl := by
    intro l
    induction l with
    | nil =>
        intro tl H
        simp only [transf_globdefs] at H
        cases H
        exact List.Forall₂.nil
    | cons ig l IH =>
        rcases ig with ⟨i, g⟩
        cases g with
        | Gfun f =>
            intro tl H
            simp only [transf_globdefs] at H
            cases HF : transf_fun i f with
            | Error msg => simp [HF] at H
            | OK tf =>
                simp only [HF] at H
                cases HL : transf_globdefs transf_fun transf_var l with
                | Error msg => simp [HL] at H
                | OK tl' =>
                    simp only [HL] at H
                    cases H
                    apply List.Forall₂.cons
                    · exact ⟨rfl,
                        match_globdef.match_globdef_fun ctx f tf
                          (linkorder_refl ctx) (FUN i f tf HF)⟩
                    · exact IH tl' HL
        | Gvar v =>
            rcases v with ⟨info, init, ro, vo⟩
            intro tl H
            simp only [transf_globdefs, transf_globvar] at H
            cases HV : transf_var i info with
            | Error msg => simp [HV] at H
            | OK tv =>
                simp only [HV] at H
                cases HL : transf_globdefs transf_fun transf_var l with
                | Error msg => simp [HL] at H
                | OK tl' =>
                    simp only [HL] at H
                    cases H
                    apply List.Forall₂.cons
                    · exact ⟨rfl,
                        match_globdef.match_globdef_var
                          (mkglobvar info init ro vo)
                          (mkglobvar tv init ro vo)
                          (match_globvar.match_globvar_intro
                            info tv init ro vo (VAR i info tv HV))⟩
                    · exact IH tl' HL
  unfold transform_partial_program2 at TRANSF
  cases HDEFS : transf_globdefs transf_fun transf_var p.prog_defs with
  | Error msg => simp [HDEFS] at TRANSF
  | OK defs =>
      simp only [HDEFS] at TRANSF
      cases TRANSF
      exact ⟨DEFS p.prog_defs defs HDEFS, rfl, rfl⟩

@[rocq_alias match_transform_partial_program_contextual]
theorem match_transform_partial_program_contextual
    {A B V : Type} [Linker A] [Linker V]
    (match_fundef : program A V → A → B → Prop)
    (transf_fun : A → Errors.res B)
    (p : program A V) (tp : program B V)
    (TRANSF : transform_partial_program transf_fun p = Errors.OK tp)
    (FUN : ∀ f tf, transf_fun f = Errors.OK tf →
      match_fundef p f tf) :
    match_program match_fundef Eq p tp := by
  unfold match_program
  apply match_transform_partial_program2 match_fundef Eq
    (fun _ f => transf_fun f) (fun _ v => Errors.OK v)
    p p tp TRANSF
  · intro i f tf H
    exact FUN f tf H
  · intro i v tv H
    cases H
    rfl

@[rocq_alias match_transform_program_contextual]
theorem match_transform_program_contextual
    {A B V : Type} [Linker A] [Linker V]
    (match_fundef : program A V → A → B → Prop)
    (transf_fun : A → B) (p : program A V)
    (FUN : ∀ f, match_fundef p f (transf_fun f)) :
    match_program match_fundef Eq p (transform_program transf_fun p) := by
  apply match_transform_partial_program_contextual match_fundef
    (fun f => Errors.OK (transf_fun f)) p
      (transform_program transf_fun p)
  · exact transform_program_partial_program A B V transf_fun p
  · intro f tf H
    cases H
    exact FUN f

@[rocq_alias match_transform_partial_program]
theorem match_transform_partial_program
    {A B V : Type} [Linker A] [Linker V]
    (transf_fun : A → Errors.res B)
    (p : program A V) (tp : program B V)
    (TRANSF : transform_partial_program transf_fun p = Errors.OK tp) :
    match_program
      (fun _ f tf => transf_fun f = Errors.OK tf) Eq p tp := by
  apply match_transform_partial_program_contextual
    (fun _ f tf => transf_fun f = Errors.OK tf)
    transf_fun p tp TRANSF
  intro f tf H
  exact H

@[rocq_alias match_transform_program]
theorem match_transform_program
    {A B V : Type} [Linker A] [Linker V]
    (transf : A → B) (p : program A V) :
    match_program
      (fun _ f tf => tf = transf f) Eq p (transform_program transf p) := by
  apply match_transform_program_contextual
    (fun _ f tf => tf = transf f) transf p
  intro f
  rfl

/-! ## Commutation between linking and program transformations -/

private theorem option_rel_none_left_inv {A B : Type}
    {R : A → B → Prop} {oy : Option B}
    (REL : option_rel R none oy) : oy = none := by
  cases REL
  rfl

private theorem option_rel_some_left_inv {A B : Type}
    {R : A → B → Prop} {x : A} {oy : Option B}
    (REL : option_rel R (some x) oy) :
    ∃ y, oy = some y ∧ R x y := by
  cases REL with
  | option_rel_some _ y MATCH => exact ⟨y, rfl, MATCH⟩

private theorem option_rel_some_right_inv {A B : Type}
    {R : A → B → Prop} {ox : Option A} {y : B}
    (REL : option_rel R ox (some y)) :
    ∃ x, ox = some x ∧ R x y := by
  cases REL with
  | option_rel_some x _ MATCH => exact ⟨x, rfl, MATCH⟩

section LINK_MATCH_PROGRAM

variable {C F1 V1 F2 V2 : Type}
variable [Linker C] [Linker F1] [Linker V1]
variable [Linker F2] [Linker V2]
variable (match_fundef : C → F1 → F2 → Prop)
variable (match_varinfo : V1 → V2 → Prop)

variable (link_match_fundef :
  ∀ ctx1 ctx2 f1 tf1 f2 tf2 f,
    link f1 f2 = some f →
    match_fundef ctx1 f1 tf1 → match_fundef ctx2 f2 tf2 →
    ∃ tf, link tf1 tf2 = some tf ∧
      (match_fundef ctx1 f tf ∨ match_fundef ctx2 f tf))

variable (link_match_varinfo :
  ∀ v1 tv1 v2 tv2 v,
    link v1 v2 = some v →
    match_varinfo v1 tv1 → match_varinfo v2 tv2 →
    ∃ tv, link tv1 tv2 = some tv ∧ match_varinfo v tv)

include link_match_varinfo in
@[rocq_alias link_match_globvar]
theorem link_match_globvar
    (v1 : globvar V1) (tv1 : globvar V2)
    (v2 : globvar V1) (tv2 : globvar V2) (v : globvar V1)
    (LINK : link v1 v2 = some v)
    (MATCH1 : match_globvar match_varinfo v1 tv1)
    (MATCH2 : match_globvar match_varinfo v2 tv2) :
    ∃ tv, link tv1 tv2 = some tv ∧
      match_globvar match_varinfo v tv := by
  cases MATCH1 with
  | match_globvar_intro i1 ti1 init1 ro1 vo1 MATCHINFO1 =>
      cases MATCH2 with
      | match_globvar_intro i2 ti2 init2 ro2 vo2 MATCHINFO2 =>
          change link_vardef _ _ = some v at LINK
          unfold link_vardef at LINK
          cases LINFO : link i1 i2 with
          | none => simp [LINFO] at LINK
          | some info =>
              cases LINIT : link init1 init2 with
              | none => simp [LINFO, LINIT] at LINK
              | some init =>
                  by_cases FLAGS : ro1 = ro2 ∧ vo1 = vo2
                  · rcases FLAGS with ⟨rfl, rfl⟩
                    simp only [LINFO, LINIT, and_self, ↓reduceIte,
                      Option.some.injEq] at LINK
                    subst v
                    rcases link_match_varinfo i1 ti1 i2 ti2 info
                        LINFO MATCHINFO1 MATCHINFO2 with
                      ⟨tinfo, TLINK, TMATCH⟩
                    refine ⟨mkglobvar tinfo init ro1 vo1, ?_, ?_⟩
                    · change link_vardef _ _ = some _
                      simp only [link_vardef, TLINK, LINIT, and_self,
                        ↓reduceIte]
                    · exact match_globvar.match_globvar_intro
                        info tinfo init ro1 vo1 TMATCH
                  · simp [LINFO, LINIT, FLAGS] at LINK

include link_match_fundef link_match_varinfo in
@[rocq_alias link_match_globdef]
theorem link_match_globdef
    (ctx1 ctx2 ctx : C)
    (g1 : globdef F1 V1) (tg1 : globdef F2 V2)
    (g2 : globdef F1 V1) (tg2 : globdef F2 V2)
    (g : globdef F1 V1)
    (ORDER1 : linkorder ctx1 ctx) (ORDER2 : linkorder ctx2 ctx)
    (LINK : link g1 g2 = some g)
    (MATCH1 : match_globdef match_fundef match_varinfo ctx1 g1 tg1)
    (MATCH2 : match_globdef match_fundef match_varinfo ctx2 g2 tg2) :
    ∃ tg, link tg1 tg2 = some tg ∧
      match_globdef match_fundef match_varinfo ctx g tg := by
  cases MATCH1 with
  | match_globdef_fun ctx1' f1 tf1 ORDER1' MATCH1' =>
      cases MATCH2 with
      | match_globdef_fun ctx2' f2 tf2 ORDER2' MATCH2' =>
          change link_def _ _ = some g at LINK
          cases LF : link f1 f2 with
          | none => simp [link_def, LF] at LINK
          | some f =>
              simp only [link_def, LF, Option.map_some,
                Option.some.injEq] at LINK
              subst g
              rcases link_match_fundef ctx1' ctx2' f1 tf1 f2 tf2 f
                  LF MATCH1' MATCH2' with
                ⟨tf, TFLINK, FMATCH⟩
              refine ⟨Gfun tf, ?_, ?_⟩
              · change (link tf1 tf2).map Gfun = some (Gfun tf)
                rw [TFLINK]
                rfl
              · cases FMATCH with
                | inl LEFT =>
                    exact match_globdef.match_globdef_fun ctx1' f tf
                      (linkorder_trans ctx1' ctx1 ctx ORDER1' ORDER1) LEFT
                | inr RIGHT =>
                    exact match_globdef.match_globdef_fun ctx2' f tf
                      (linkorder_trans ctx2' ctx2 ctx ORDER2' ORDER2) RIGHT
      | match_globdef_var v2 tv2 MATCH2' =>
          change link_def (Gfun f1) (Gvar v2) = some g at LINK
          simp [link_def] at LINK
  | match_globdef_var v1 tv1 MATCH1' =>
      cases MATCH2 with
      | match_globdef_fun ctx2' f2 tf2 ORDER2' MATCH2' =>
          change link_def (Gvar v1) (Gfun f2) = some g at LINK
          simp [link_def] at LINK
      | match_globdef_var v2 tv2 MATCH2' =>
          change link_def _ _ = some g at LINK
          cases LV : link v1 v2 with
          | none => simp [link_def, LV] at LINK
          | some v =>
              simp only [link_def, LV, Option.map_some,
                Option.some.injEq] at LINK
              subst g
              rcases link_match_globvar match_varinfo link_match_varinfo
                  v1 tv1 v2 tv2 v LV MATCH1' MATCH2' with
                ⟨tv, TVLINK, TVMATCH⟩
              refine ⟨Gvar tv, ?_, ?_⟩
              · change (link tv1 tv2).map Gvar = some (Gvar tv)
                rw [TVLINK]
                rfl
              · exact match_globdef.match_globdef_var v tv TVMATCH

@[rocq_alias match_globdef_linkorder]
theorem match_globdef_linkorder
    (ctx ctx' : C) (g : globdef F1 V1) (tg : globdef F2 V2)
    (MATCH : match_globdef match_fundef match_varinfo ctx g tg)
    (ORDER : linkorder ctx ctx') :
    match_globdef match_fundef match_varinfo ctx' g tg := by
  cases MATCH with
  | match_globdef_fun ctx0 f tf ORDER0 MATCH0 =>
      exact match_globdef.match_globdef_fun ctx0 f tf
        (linkorder_trans ctx0 ctx ctx' ORDER0 ORDER) MATCH0
  | match_globdef_var v tv MATCH0 =>
      exact match_globdef.match_globdef_var v tv MATCH0

include link_match_fundef link_match_varinfo in
@[rocq_alias link_match_program]
theorem link_match_program
    (ctx1 ctx2 ctx : C)
    (p1 p2 : program F1 V1) (tp1 tp2 : program F2 V2)
    (p : program F1 V1)
    (LINK : link p1 p2 = some p)
    (MATCH1 : match_program_gen match_fundef match_varinfo ctx1 p1 tp1)
    (MATCH2 : match_program_gen match_fundef match_varinfo ctx2 p2 tp2)
    (ORDER1 : linkorder ctx1 ctx) (ORDER2 : linkorder ctx2 ctx) :
    ∃ tp, link tp1 tp2 = some tp ∧
      match_program_gen match_fundef match_varinfo ctx p tp := by
  rcases link_prog_inv p1 p2 p LINK with ⟨MAIN, BOTH, PROGRAM⟩
  let tp : program F2 V2 :=
    { prog_main := tp1.prog_main
      prog_public := tp1.prog_public ++ tp2.prog_public
      prog_defs := PTree.elements
        (PTree.combine link_prog_merge
          (prog_defmap tp1) (prog_defmap tp2)) }
  have TARGET_LINK : link_prog tp1 tp2 = some tp := by
    apply link_prog_succeeds tp1 tp2
    · calc
        tp1.prog_main = p1.prog_main := MATCH1.2.1
        _ = p2.prog_main := MAIN
        _ = tp2.prog_main := MATCH2.2.1.symm
    · intro id tg1 tg2 GET1 GET2
      have REL1 := match_program_defmap match_fundef match_varinfo
        ctx1 p1 tp1 MATCH1 id
      have REL2 := match_program_defmap match_fundef match_varinfo
        ctx2 p2 tp2 MATCH2 id
      rw [GET1] at REL1
      rw [GET2] at REL2
      rcases option_rel_some_right_inv REL1 with
        ⟨g1, SGET1, GMATCH1⟩
      rcases option_rel_some_right_inv REL2 with
        ⟨g2, SGET2, GMATCH2⟩
      rcases BOTH id g1 g2 SGET1 SGET2 with
        ⟨PUBLIC1, PUBLIC2, g, GLINK⟩
      rcases link_match_globdef match_fundef match_varinfo
          link_match_fundef link_match_varinfo
          ctx1 ctx2 ctx g1 tg1 g2 tg2 g
          ORDER1 ORDER2 GLINK GMATCH1 GMATCH2 with
        ⟨tg, TGLINK, _TGMATCH⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [MATCH1.2.2]
        exact PUBLIC1
      · rw [MATCH2.2.2]
        exact PUBLIC2
      · intro ABSURD
        rw [TGLINK] at ABSURD
        contradiction
  refine ⟨tp, ?_, ?_⟩
  · change link_prog tp1 tp2 = some tp
    exact TARGET_LINK
  · rw [PROGRAM]
    refine ⟨?_, ?_, ?_⟩
    · apply PTree.elements_canonical_order'
        (match_globdef match_fundef match_varinfo ctx)
      intro id
      rw [PTree.gcombine link_prog_merge (by rfl),
        PTree.gcombine link_prog_merge (by rfl)]
      have REL1 := match_program_defmap match_fundef match_varinfo
        ctx1 p1 tp1 MATCH1 id
      have REL2 := match_program_defmap match_fundef match_varinfo
        ctx2 p2 tp2 MATCH2 id
      cases SGET1 : PTree.get id (prog_defmap p1) with
      | none =>
          have TGET1 : PTree.get id (prog_defmap tp1) = none :=
            option_rel_none_left_inv (by
              rw [SGET1] at REL1
              exact REL1)
          cases SGET2 : PTree.get id (prog_defmap p2) with
          | none =>
              have TGET2 : PTree.get id (prog_defmap tp2) = none :=
                option_rel_none_left_inv (by
                  rw [SGET2] at REL2
                  exact REL2)
              rw [TGET1, TGET2]
              exact option_rel_none
          | some g2 =>
              rcases option_rel_some_left_inv (by
                  rw [SGET2] at REL2
                  exact REL2) with
                ⟨tg2, TGET2, GMATCH2⟩
              rw [TGET1, TGET2]
              exact option_rel_some g2 tg2
                (match_globdef_linkorder match_fundef match_varinfo
                  ctx2 ctx g2 tg2 GMATCH2 ORDER2)
      | some g1 =>
          rcases option_rel_some_left_inv (by
              rw [SGET1] at REL1
              exact REL1) with
            ⟨tg1, TGET1, GMATCH1⟩
          cases SGET2 : PTree.get id (prog_defmap p2) with
          | none =>
              have TGET2 : PTree.get id (prog_defmap tp2) = none :=
                option_rel_none_left_inv (by
                  rw [SGET2] at REL2
                  exact REL2)
              rw [TGET1, TGET2]
              exact option_rel_some g1 tg1
                (match_globdef_linkorder match_fundef match_varinfo
                  ctx1 ctx g1 tg1 GMATCH1 ORDER1)
          | some g2 =>
              rcases option_rel_some_left_inv (by
                  rw [SGET2] at REL2
                  exact REL2) with
                ⟨tg2, TGET2, GMATCH2⟩
              rcases BOTH id g1 g2 SGET1 SGET2 with
                ⟨_PUBLIC1, _PUBLIC2, g, GLINK⟩
              rcases link_match_globdef match_fundef match_varinfo
                  link_match_fundef link_match_varinfo
                  ctx1 ctx2 ctx g1 tg1 g2 tg2 g
                  ORDER1 ORDER2 GLINK GMATCH1 GMATCH2 with
                ⟨tg, TGLINK, TGMATCH⟩
              rw [TGET1, TGET2]
              simp only [link_prog_merge]
              rw [GLINK, TGLINK]
              exact option_rel_some g tg TGMATCH
    · exact MATCH1.2.1
    · change tp1.prog_public ++ tp2.prog_public =
        p1.prog_public ++ p2.prog_public
      rw [MATCH1.2.2, MATCH2.2.2]

end LINK_MATCH_PROGRAM

@[rocq_alias TransfLink]
class TransfLink {A B : Type} [Linker A] [Linker B]
    (transf : A → B → Prop) : Prop where
  transf_link : ∀ (p1 p2 : A) (tp1 tp2 : B) (p : A),
    link p1 p2 = some p → transf p1 tp1 → transf p2 tp2 →
    ∃ tp, link tp1 tp2 = some tp ∧ transf p tp

export TransfLink (transf_link)

@[rocq_alias link_transf_partial_fundef]
theorem link_transf_partial_fundef
    (A B : Type) (tr1 tr2 : A → Errors.res B)
    (f1 f2 : fundef A) (tf1 tf2 : fundef B) (f : fundef A)
    (LINK : link f1 f2 = some f)
    (TRANSF1 : transf_partial_fundef tr1 f1 = Errors.OK tf1)
    (TRANSF2 : transf_partial_fundef tr2 f2 = Errors.OK tf2) :
    ∃ tf, link tf1 tf2 = some tf ∧
      (transf_partial_fundef tr1 f = Errors.OK tf ∨
       transf_partial_fundef tr2 f = Errors.OK tf) := by
  cases f1 with
  | Internal fn1 =>
      cases TF1 : tr1 fn1 with
      | Error msg => simp [transf_partial_fundef, TF1] at TRANSF1
      | OK tfn1 =>
          simp only [transf_partial_fundef, TF1] at TRANSF1
          cases TRANSF1
          cases f2 with
          | Internal fn2 =>
              change link_fundef _ _ = some f at LINK
              simp [link_fundef] at LINK
          | External ef2 =>
              simp only [transf_partial_fundef] at TRANSF2
              cases TRANSF2
              change link_fundef _ _ = some f at LINK
              cases ef2 <;> simp [link_fundef] at LINK
              case EF_external id sg =>
                subst f
                exact ⟨Internal tfn1, rfl, Or.inl (by
                  simp only [transf_partial_fundef, TF1])⟩
  | External ef1 =>
      simp only [transf_partial_fundef] at TRANSF1
      cases TRANSF1
      cases f2 with
      | Internal fn2 =>
          cases TF2 : tr2 fn2 with
          | Error msg => simp [transf_partial_fundef, TF2] at TRANSF2
          | OK tfn2 =>
              simp only [transf_partial_fundef, TF2] at TRANSF2
              cases TRANSF2
              change link_fundef _ _ = some f at LINK
              cases ef1 <;> simp [link_fundef] at LINK
              case EF_external id sg =>
                subst f
                exact ⟨Internal tfn2, rfl, Or.inr (by
                  simp only [transf_partial_fundef, TF2])⟩
      | External ef2 =>
          simp only [transf_partial_fundef] at TRANSF2
          cases TRANSF2
          change link_fundef _ _ = some f at LINK
          by_cases SAME : ef1 = ef2
          · subst ef2
            simp [link_fundef] at LINK
            subst f
            refine ⟨External ef1, ?_, Or.inl rfl⟩
            change link_fundef (External ef1) (External ef1) =
              some (External ef1)
            simp [link_fundef]
          · simp [link_fundef, SAME] at LINK

@[rocq_alias TransfPartialContextualLink]
opaque TransfPartialContextualLink
    {A B C V : Type} [Linker V]
    (tr_fun : C → A → Errors.res B)
    (ctx_for : program (fundef A) V → C) :
    TransfLink
      (fun p1 : program (fundef A) V =>
        fun p2 : program (fundef B) V =>
          match_program
            (fun cu f tf =>
              transf_partial_fundef (tr_fun (ctx_for cu)) f = Errors.OK tf)
            Eq p1 p2) := by
  apply TransfLink.mk
  intro p1 p2 tp1 tp2 p LINK MATCH1 MATCH2
  have ORDERS := link_linkorder p1 p2 p LINK
  apply link_match_program
    (fun cu f tf =>
      transf_partial_fundef (tr_fun (ctx_for cu)) f = Errors.OK tf)
    Eq
    (fun ctx1 ctx2 f1 tf1 f2 tf2 f FLINK TRANSF1 TRANSF2 =>
      link_transf_partial_fundef A B
        (tr_fun (ctx_for ctx1)) (tr_fun (ctx_for ctx2))
        f1 f2 tf1 tf2 f FLINK TRANSF1 TRANSF2)
    (fun v1 tv1 v2 tv2 v VLINK VMATCH1 VMATCH2 => by
      subst tv1
      subst tv2
      exact ⟨v, VLINK, rfl⟩)
    p1 p2 p p1 p2 tp1 tp2 p LINK MATCH1 MATCH2 ORDERS.1 ORDERS.2

attribute [instance] TransfPartialContextualLink

@[rocq_alias TransfPartialLink]
opaque TransfPartialLink {A B V : Type} [Linker V]
    (tr_fun : A → Errors.res B) :
    TransfLink
      (fun p1 : program (fundef A) V =>
        fun p2 : program (fundef B) V =>
          match_program
            (fun _ f tf => transf_partial_fundef tr_fun f = Errors.OK tf)
            Eq p1 p2) :=
  TransfPartialContextualLink (fun _ => tr_fun) (fun _ => ())

attribute [instance] TransfPartialLink

private theorem transf_partial_fundef_total
    {A B : Type} (tr : A → B) (f : fundef A) :
    transf_partial_fundef (fun x => Errors.OK (tr x)) f =
      Errors.OK (transf_fundef tr f) := by
  cases f <;> rfl

@[rocq_alias TransfTotallContextualLink]
opaque TransfTotallContextualLink
    {A B C V : Type} [Linker V]
    (tr_fun : C → A → B)
    (ctx_for : program (fundef A) V → C) :
    TransfLink
      (fun p1 : program (fundef A) V =>
        fun p2 : program (fundef B) V =>
          match_program
            (fun cu f tf => tf = transf_fundef (tr_fun (ctx_for cu)) f)
            Eq p1 p2) := by
  apply TransfLink.mk
  intro p1 p2 tp1 tp2 p LINK MATCH1 MATCH2
  have ORDERS := link_linkorder p1 p2 p LINK
  apply link_match_program
    (fun cu f tf => tf = transf_fundef (tr_fun (ctx_for cu)) f)
    Eq
    (fun ctx1 ctx2 f1 tf1 f2 tf2 f FLINK TRANSF1 TRANSF2 => by
      subst tf1
      subst tf2
      rcases link_transf_partial_fundef A B
          (fun x => Errors.OK (tr_fun (ctx_for ctx1) x))
          (fun x => Errors.OK (tr_fun (ctx_for ctx2) x))
          f1 f2
          (transf_fundef (tr_fun (ctx_for ctx1)) f1)
          (transf_fundef (tr_fun (ctx_for ctx2)) f2)
          f FLINK
          (transf_partial_fundef_total (tr_fun (ctx_for ctx1)) f1)
          (transf_partial_fundef_total (tr_fun (ctx_for ctx2)) f2) with
        ⟨tf, TFLINK, FMATCH⟩
      refine ⟨tf, TFLINK, ?_⟩
      cases FMATCH with
      | inl LEFT =>
          have CANON := transf_partial_fundef_total
            (tr_fun (ctx_for ctx1)) f
          rw [CANON] at LEFT
          cases LEFT
          exact Or.inl rfl
      | inr RIGHT =>
          have CANON := transf_partial_fundef_total
            (tr_fun (ctx_for ctx2)) f
          rw [CANON] at RIGHT
          cases RIGHT
          exact Or.inr rfl)
    (fun v1 tv1 v2 tv2 v VLINK VMATCH1 VMATCH2 => by
      subst tv1
      subst tv2
      exact ⟨v, VLINK, rfl⟩)
    p1 p2 p p1 p2 tp1 tp2 p LINK MATCH1 MATCH2 ORDERS.1 ORDERS.2

attribute [instance] TransfTotallContextualLink

@[rocq_alias TransfTotalLink]
opaque TransfTotalLink {A B V : Type} [Linker V]
    (tr_fun : A → B) :
    TransfLink
      (fun p1 : program (fundef A) V =>
        fun p2 : program (fundef B) V =>
          match_program
            (fun _ f tf => tf = transf_fundef tr_fun f)
            Eq p1 p2) :=
  TransfTotallContextualLink (fun _ => tr_fun) (fun _ => ())

attribute [instance] TransfTotalLink

/-! ## Linking a nonempty list of compilation units -/

@[rocq_alias link_list]
def link_list {A : Type} [Linker A] : Coqlib.nlist A → Option A
  | .nbase a => some a
  | .ncons a tail =>
      match link_list tail with
      | none => none
      | some b => link a b

@[rocq_alias link_list_linkorder]
theorem link_list_linkorder {A : Type} [Linker A]
    (a : A) (l : Coqlib.nlist A) (b : A)
    (Hlink : link_list l = some b) (Hin : Coqlib.nIn a l) :
    linkorder a b := by
  induction l generalizing b with
  | nbase x =>
      simp only [link_list] at Hlink
      cases Hlink
      simp only [Coqlib.nIn] at Hin
      subst a
      exact linkorder_refl x
  | ncons x tail IH =>
      simp only [link_list] at Hlink
      cases Htail : link_list tail with
      | none => simp [Htail] at Hlink
      | some tailResult =>
          rw [Htail] at Hlink
          have Horders := link_linkorder x tailResult b Hlink
          simp only [Coqlib.nIn] at Hin
          rcases Hin with rfl | Hin
          · exact Horders.1
          · exact linkorder_trans a tailResult b
              (IH tailResult Htail Hin) Horders.2

@[rocq_alias link_list_match]
theorem link_list_match {A B : Type} [Linker A] [Linker B]
    (prog_match : A → B → Prop) [TransfLink prog_match]
    (al : Coqlib.nlist A) (bl : Coqlib.nlist B)
    (MATCH : Coqlib.nlist_forall2 prog_match al bl)
    (a : A) (LINK : link_list al = some a) :
    ∃ b, link_list bl = some b ∧ prog_match a b := by
  induction MATCH generalizing a with
  | nbase_forall2 src tgt HMATCH =>
      simp only [link_list] at LINK
      cases LINK
      exact ⟨tgt, rfl, HMATCH⟩
  | ncons_forall2 src srcs tgt tgts HMATCH _ IH =>
      simp only [link_list] at LINK ⊢
      cases SRCLINK : link_list srcs with
      | none =>
          rw [SRCLINK] at LINK
          contradiction
      | some src' =>
          rw [SRCLINK] at LINK
          rcases IH src' SRCLINK with ⟨tgt', TGTLINK, TAILMATCH⟩
          rcases transf_link src src' tgt tgt' a
              LINK HMATCH TAILMATCH with
            ⟨b, BLINK, BMATCH⟩
          rw [TGTLINK]
          exact ⟨b, BLINK, BMATCH⟩

/-! ## Linking and composition of compilation passes -/

@[rocq_alias Language]
structure Language : Type 1 where
  lang_prog : Type
  lang_link : Linker lang_prog

instance : CoeSort Language (Type 0) := ⟨Language.lang_prog⟩

@[rocq_alias Language_gen]
def Language_gen (A : Type) (L : Linker A) : Language :=
  ⟨A, L⟩

@[rocq_alias Pass]
structure Pass (S T : Language) where
  pass_match : S → T → Prop
  pass_match_link : @TransfLink S T S.lang_link T.lang_link pass_match

instance {S T : Language} : CoeFun (Pass S T) (fun _ => S → T → Prop) :=
  ⟨Pass.pass_match⟩

@[rocq_alias mkpass]
def mkpass {S T : Language} (pass_match : S → T → Prop)
    [TL : @TransfLink S T S.lang_link T.lang_link pass_match] :
    Pass S T :=
  ⟨pass_match, TL⟩

@[rocq_alias pass_identity]
def pass_identity (l : Language) : Pass l l where
  pass_match := Eq
  pass_match_link := by
    letI : Linker l := l.lang_link
    apply TransfLink.mk
    intro p1 p2 tp1 tp2 p LINK MATCH1 MATCH2
    subst tp1
    subst tp2
    exact ⟨p, LINK, rfl⟩

@[rocq_alias pass_compose]
def pass_compose {l1 l2 l3 : Language}
    (pass : Pass l1 l2) (pass' : Pass l2 l3) : Pass l1 l3 where
  pass_match := fun p1 p3 =>
    ∃ p2, pass.pass_match p1 p2 ∧ pass'.pass_match p2 p3
  pass_match_link := by
    letI : Linker l1 := l1.lang_link
    letI : Linker l2 := l2.lang_link
    letI : Linker l3 := l3.lang_link
    apply TransfLink.mk
    intro p1 p2 tp1 tp2 p LINK MATCH1 MATCH2
    rcases MATCH1 with ⟨ip1, MATCH11, MATCH12⟩
    rcases MATCH2 with ⟨ip2, MATCH21, MATCH22⟩
    rcases pass.pass_match_link.transf_link
        p1 p2 ip1 ip2 p LINK MATCH11 MATCH21 with
      ⟨ip, ILINK, IMATCH⟩
    rcases pass'.pass_match_link.transf_link
        ip1 ip2 tp1 tp2 ip ILINK MATCH12 MATCH22 with
      ⟨tp, TPLINK, TMATCH⟩
    exact ⟨tp, TPLINK, ip, IMATCH, TMATCH⟩

@[rocq_alias Passes]
inductive Passes : Language → Language → Type 1 where
  | pass_nil (l : Language) : Passes l l
  | pass_cons {l1 l2 l3 : Language} :
      Pass l1 l2 → Passes l2 l3 → Passes l1 l3

export Passes (pass_nil pass_cons)

scoped infixr:60 " ::: " => Passes.pass_cons

@[rocq_alias compose_passes]
def compose_passes {l l' : Language} (passes : Passes l l') :
    Pass l l' :=
  match passes with
  | .pass_nil _ => pass_identity _
  | .pass_cons pass passes => pass_compose pass (compose_passes passes)

@[rocq_alias nlist_forall2_identity]
theorem nlist_forall2_identity (A : Type)
    (la lb : Coqlib.nlist A)
    (MATCH : Coqlib.nlist_forall2 Eq la lb) : la = lb := by
  induction MATCH with
  | nbase_forall2 a b EQ =>
      subst b
      rfl
  | ncons_forall2 a tailA b tailB EQ _ IH =>
      subst b
      rw [IH]

@[rocq_alias nlist_forall2_compose_inv]
theorem nlist_forall2_compose_inv
    (A B C : Type) (R1 : A → B → Prop) (R2 : B → C → Prop)
    (la : Coqlib.nlist A) (lc : Coqlib.nlist C)
    (MATCH : Coqlib.nlist_forall2
      (fun a c => ∃ b, R1 a b ∧ R2 b c) la lc) :
    ∃ lb : Coqlib.nlist B,
      Coqlib.nlist_forall2 R1 la lb ∧
      Coqlib.nlist_forall2 R2 lb lc := by
  induction MATCH with
  | nbase_forall2 a c MATCH =>
      rcases MATCH with ⟨b, MATCH1, MATCH2⟩
      exact ⟨Coqlib.nbase b,
        Coqlib.nbase_forall2 a b MATCH1,
        Coqlib.nbase_forall2 b c MATCH2⟩
  | ncons_forall2 a tailA c tailC MATCH _ IH =>
      rcases MATCH with ⟨b, MATCH1, MATCH2⟩
      rcases IH with ⟨tailB, TAIL1, TAIL2⟩
      exact ⟨Coqlib.ncons b tailB,
        Coqlib.ncons_forall2 a tailA b tailB MATCH1 TAIL1,
        Coqlib.ncons_forall2 b tailB c tailC MATCH2 TAIL2⟩

@[rocq_alias link_list_compose_passes]
theorem link_list_compose_passes
    (src tgt : Language) (passes : Passes src tgt)
    (src_units : Coqlib.nlist src) (tgt_units : Coqlib.nlist tgt)
    (MATCH : Coqlib.nlist_forall2
      (compose_passes passes).pass_match src_units tgt_units)
    (src_prog : src)
    (LINK : @link_list src src.lang_link src_units = some src_prog) :
    ∃ tgt_prog,
      @link_list tgt tgt.lang_link tgt_units = some tgt_prog ∧
      (compose_passes passes).pass_match src_prog tgt_prog := by
  induction passes with
  | pass_nil l =>
      change Coqlib.nlist_forall2 Eq src_units tgt_units at MATCH
      have UNITS := nlist_forall2_identity l src_units tgt_units MATCH
      subst tgt_units
      exact ⟨src_prog, LINK, rfl⟩
  | @pass_cons l1 l2 l3 pass passes IH =>
      change Coqlib.nlist_forall2
        (fun a c => ∃ b, pass.pass_match a b ∧
          (compose_passes passes).pass_match b c)
        src_units tgt_units at MATCH
      rcases nlist_forall2_compose_inv l1 l2 l3
          pass.pass_match (compose_passes passes).pass_match
          src_units tgt_units MATCH with
        ⟨interm_units, MATCH1, MATCH2⟩
      letI : Linker l1 := l1.lang_link
      letI : Linker l2 := l2.lang_link
      letI : TransfLink pass.pass_match := pass.pass_match_link
      rcases link_list_match pass.pass_match
          src_units interm_units MATCH1 src_prog LINK with
        ⟨interm_prog, INTERM_LINK, INTERM_MATCH⟩
      rcases IH interm_units tgt_units MATCH2
          interm_prog INTERM_LINK with
        ⟨tgt_prog, TARGET_LINK, TARGET_MATCH⟩
      exact ⟨tgt_prog, TARGET_LINK,
        interm_prog, INTERM_MATCH, TARGET_MATCH⟩

/- Rocq seals these global linker instances after their construction. -/
set_option allowUnsafeReducibility true in
attribute [irreducible]
  Linker_fundef Linker_varinit Linker_vardef Linker_unit Linker_def Linker_prog

end ClightPlus
