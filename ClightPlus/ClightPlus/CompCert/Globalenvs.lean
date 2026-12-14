/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.CompCert.Memory
public import ClightPlus.CompCert.Linking
public meta import Iris.Std.RocqPorting

@[expose] public section

-- PTree indexes blocks using their Pos representation.
set_option backward.isDefEq.respectTransparency.types false

namespace ClightPlus

noncomputable def store_zeros_nat (m : mem) (b : block) (p : _root_.Int) : Nat → Option mem
  | 0 => some m
  | n + 1 => (Mem.store Mint8unsigned m b p Vzero).bind
      (fun m' => store_zeros_nat m' b (p + 1) n)

@[rocq_alias store_zeros]
noncomputable def store_zeros (m : mem) (b : block) (p n : _root_.Int) : Option mem :=
  store_zeros_nat m b p n.toNat

namespace Senv

@[rocq_alias Senv.t]
structure t : Type where
  find_symbol : ident → Option block
  public_symbol : ident → Bool
  invert_symbol : block → Option ident
  block_is_volatile : block → Bool
  nextblock : block
  find_symbol_injective : ∀ id1 id2 b,
    find_symbol id1 = some b → find_symbol id2 = some b → id1 = id2
  invert_find_symbol : ∀ id b,
    invert_symbol b = some id → find_symbol id = some b
  find_invert_symbol : ∀ id b,
    find_symbol id = some b → invert_symbol b = some id
  public_symbol_exists : ∀ id,
    public_symbol id = true → ∃ b, find_symbol id = some b
  find_symbol_below : ∀ id b,
    find_symbol id = some b → Plt b nextblock
  block_is_volatile_below : ∀ b,
    block_is_volatile b = true → Plt b nextblock

@[rocq_alias Senv.symbol_address]
def symbol_address (ge : t) (id : ident) (ofs : ptrofs) : val :=
  match ge.find_symbol id with
  | some b => Vptr b ofs
  | none => Vundef

@[rocq_alias Senv.shift_symbol_address]
theorem shift_symbol_address (ge : t) (id : ident) (ofs delta : ptrofs) :
    symbol_address ge id (Ptrofs.add ofs delta) =
      Val.offset_ptr (symbol_address ge id ofs) delta := by
  cases H : ge.find_symbol id <;>
    simp [symbol_address, H, Val.offset_ptr]

@[rocq_alias Senv.shift_symbol_address_32]
theorem shift_symbol_address_32 (ge : t) (id : ident) (ofs : ptrofs)
    (n : int) (H : Archi.ptr64 = false) :
    symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int n)) =
      Val.add (symbol_address ge id ofs) (Vint n) := by
  cases HSYM : ge.find_symbol id <;>
    simp [symbol_address, HSYM, Val.add, H]

@[rocq_alias Senv.shift_symbol_address_64]
theorem shift_symbol_address_64 (ge : t) (id : ident) (ofs : ptrofs)
    (n : int64) (H : Archi.ptr64 = true) :
    symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int64 n)) =
      Val.addl (symbol_address ge id ofs) (Vlong n) := by
  cases HSYM : ge.find_symbol id <;>
    simp [symbol_address, HSYM, Val.addl, H]

@[rocq_alias Senv.equiv]
def equiv (se1 se2 : t) : Prop :=
  (∀ id, se2.find_symbol id = se1.find_symbol id) ∧
  (∀ id, se2.public_symbol id = se1.public_symbol id) ∧
  (∀ b, se2.block_is_volatile b = se1.block_is_volatile b)

end Senv

namespace Genv

@[rocq_alias Genv.t]
structure t (F V : Type) : Type where
  genv_public : List ident
  genv_symb : PTree.t block
  genv_defs : PTree.t (globdef F V)
  genv_next : block
  genv_symb_range : ∀ id b,
    PTree.get id genv_symb = some b → Plt b genv_next
  genv_defs_range : ∀ b g,
    PTree.get b genv_defs = some g → Plt b genv_next
  genv_vars_inj : ∀ id1 id2 b,
    PTree.get id1 genv_symb = some b →
    PTree.get id2 genv_symb = some b → id1 = id2

@[rocq_alias Genv.find_symbol]
def find_symbol {F V : Type} (ge : t F V) (id : ident) : Option block :=
  PTree.get id ge.genv_symb

@[rocq_alias Genv.symbol_address]
def symbol_address {F V : Type} (ge : t F V) (id : ident)
    (ofs : ptrofs) : val :=
  match find_symbol ge id with
  | some b => Vptr b ofs
  | none => Vundef

@[rocq_alias Genv.shift_symbol_address]
theorem shift_symbol_address {F V : Type} (ge : t F V) (id : ident)
    (ofs delta : ptrofs) :
    symbol_address ge id (Ptrofs.add ofs delta) =
      Val.offset_ptr (symbol_address ge id ofs) delta := by
  cases H : find_symbol ge id <;>
    simp [symbol_address, H, Val.offset_ptr]

@[rocq_alias Genv.shift_symbol_address_32]
theorem shift_symbol_address_32 {F V : Type} (ge : t F V) (id : ident)
    (ofs : ptrofs) (n : int) (H : Archi.ptr64 = false) :
    symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int n)) =
      Val.add (symbol_address ge id ofs) (Vint n) := by
  cases HSYM : find_symbol ge id <;>
    simp [symbol_address, HSYM, Val.add, H]

@[rocq_alias Genv.shift_symbol_address_64]
theorem shift_symbol_address_64 {F V : Type} (ge : t F V) (id : ident)
    (ofs : ptrofs) (n : int64) (H : Archi.ptr64 = true) :
    symbol_address ge id (Ptrofs.add ofs (Ptrofs.of_int64 n)) =
      Val.addl (symbol_address ge id ofs) (Vlong n) := by
  cases HSYM : find_symbol ge id <;>
    simp [symbol_address, HSYM, Val.addl, H]

@[rocq_alias Genv.find_def]
def find_def {F V : Type} (ge : t F V) (b : block) : Option (globdef F V) :=
  PTree.get b ge.genv_defs

@[rocq_alias Genv.find_funct_ptr]
def find_funct_ptr {F V : Type} (ge : t F V) (b : block) : Option F :=
  match find_def ge b with
  | some (Gfun f) => some f
  | _ => none

@[rocq_alias Genv.find_funct]
def find_funct {F V : Type} (ge : t F V) (v : val) : Option F :=
  match v with
  | Vptr b ofs => if ofs = Ptrofs.zero then find_funct_ptr ge b else none
  | _ => none

@[rocq_alias Genv.find_funct_inv]
theorem find_funct_inv {F V : Type} (ge : t F V) (v : val) (f : F)
    (FIND : find_funct ge v = some f) :
    ∃ b, v = Vptr b Ptrofs.zero := by
  cases v with
  | Vptr b ofs =>
      unfold find_funct at FIND
      by_cases EQ : ofs = Ptrofs.zero
      · exact ⟨b, congrArg (Vptr b) EQ⟩
      · simp [EQ] at FIND
  | Vundef => simp [find_funct] at FIND
  | Vint n => simp [find_funct] at FIND
  | Vlong n => simp [find_funct] at FIND
  | Vfloat n => simp [find_funct] at FIND
  | Vsingle n => simp [find_funct] at FIND

@[rocq_alias Genv.find_funct_find_funct_ptr]
theorem find_funct_find_funct_ptr {F V : Type} (ge : t F V) (b : block) :
    find_funct ge (Vptr b Ptrofs.zero) = find_funct_ptr ge b := by
  simp [find_funct]

@[rocq_alias Genv.public_symbol]
def public_symbol {F V : Type} (ge : t F V) (id : ident) : Bool :=
  match find_symbol ge id with
  | none => false
  | some _ => decide (id ∈ ge.genv_public)

def invert_symbol_list (b : block) : List (ident × block) → Option ident
  | [] => none
  | (id, b') :: tl => if b = b' then some id else invert_symbol_list b tl

theorem invert_symbol_list_sound (b : block)
    (l : List (ident × block)) (id : ident)
    (H : invert_symbol_list b l = some id) : (id, b) ∈ l := by
  induction l with
  | nil =>
      simp only [invert_symbol_list] at H
      contradiction
  | cons hd tl IH =>
      rcases hd with ⟨id', b'⟩
      by_cases EQ : b = b'
      · simp only [invert_symbol_list, if_pos EQ] at H
        have HID : id' = id := Option.some.inj H
        subst id
        subst b'
        exact List.mem_cons_self
      · simp only [invert_symbol_list, if_neg EQ] at H
        exact List.mem_cons_of_mem _ (IH H)

theorem invert_symbol_list_exists (b : block)
    (l : List (ident × block)) (id : ident) (H : (id, b) ∈ l) :
    ∃ id', invert_symbol_list b l = some id' := by
  induction l with
  | nil => exact (List.not_mem_nil H).elim
  | cons hd tl IH =>
      rcases hd with ⟨id', b'⟩
      cases H with
      | head =>
        exact ⟨id, by simp [invert_symbol_list]⟩
      | tail _ HTAIL =>
        rcases IH HTAIL with ⟨id'', HID⟩
        by_cases EQ : b = b'
        · exact ⟨id', by simp only [invert_symbol_list, if_pos EQ]⟩
        · exact ⟨id'', by simp only [invert_symbol_list, if_neg EQ, HID]⟩

@[rocq_alias Genv.invert_symbol]
def invert_symbol {F V : Type} (ge : t F V) (b : block) : Option ident :=
  invert_symbol_list b (PTree.elements ge.genv_symb)

@[rocq_alias Genv.find_var_info]
def find_var_info {F V : Type} (ge : t F V) (b : block) : Option (globvar V) :=
  match find_def ge b with
  | some (Gvar v) => some v
  | _ => none

@[rocq_alias Genv.block_is_volatile]
def block_is_volatile {F V : Type} (ge : t F V) (b : block) : Bool :=
  match find_var_info ge b with
  | none => false
  | some gv => gv.gvar_volatile

@[rocq_alias Genv.public_symbol_exists]
theorem public_symbol_exists {F V : Type} (ge : t F V) (id : ident)
    (H : public_symbol ge id = true) :
    ∃ b, find_symbol ge id = some b := by
  cases EQ : find_symbol ge id with
  | none =>
      simp only [public_symbol, EQ] at H
      contradiction
  | some b => exact ⟨b, rfl⟩

@[rocq_alias Genv.invert_find_symbol]
theorem invert_find_symbol {F V : Type} (ge : t F V) (id : ident) (b : block)
    (H : invert_symbol ge b = some id) :
    find_symbol ge id = some b := by
  unfold invert_symbol at H
  have HMEM : (id, b) ∈ PTree.elements ge.genv_symb := by
    exact invert_symbol_list_sound b _ id H
  exact PTree.elements_complete ge.genv_symb id b HMEM

@[rocq_alias Genv.find_invert_symbol]
theorem find_invert_symbol {F V : Type} (ge : t F V) (id : ident) (b : block)
    (H : find_symbol ge id = some b) :
    invert_symbol ge b = some id := by
  have HMEM : (id, b) ∈ PTree.elements ge.genv_symb :=
    PTree.elements_correct ge.genv_symb id b H
  rcases invert_symbol_list_exists b _ id HMEM with ⟨id', HID⟩
  have HGET : find_symbol ge id' = some b := by
    exact PTree.elements_complete ge.genv_symb id' b
      (invert_symbol_list_sound b _ id' HID)
  have EQ : id' = id := ge.genv_vars_inj id' id b HGET H
  subst id'
  unfold invert_symbol
  exact HID

@[rocq_alias Genv.find_funct_ptr_iff]
theorem find_funct_ptr_iff {F V : Type} (ge : t F V) (b : block) (f : F) :
    find_funct_ptr ge b = some f ↔ find_def ge b = some (Gfun f) := by
  unfold find_funct_ptr
  cases HDEF : find_def ge b with
  | none => simp
  | some gd =>
      cases gd <;> simp

@[rocq_alias Genv.find_var_info_iff]
theorem find_var_info_iff {F V : Type} (ge : t F V) (b : block) (v : globvar V) :
    find_var_info ge b = some v ↔ find_def ge b = some (Gvar v) := by
  unfold find_var_info
  cases H : find_def ge b with
  | none => simp
  | some g =>
      cases g <;> simp

@[rocq_alias Genv.block_is_volatile_below]
theorem block_is_volatile_below {F V : Type} (ge : t F V) (b : block)
    (H : block_is_volatile ge b = true) : Plt b ge.genv_next := by
  cases HGV : find_var_info ge b with
  | none =>
      simp only [block_is_volatile, HGV] at H
      contradiction
  | some gv =>
      apply ge.genv_defs_range b (Gvar gv)
      exact (find_var_info_iff ge b gv).mp HGV

@[rocq_alias Genv.to_senv]
def to_senv {F V : Type} (ge : t F V) : Senv.t where
  find_symbol := find_symbol ge
  public_symbol := public_symbol ge
  invert_symbol := invert_symbol ge
  block_is_volatile := block_is_volatile ge
  nextblock := ge.genv_next
  find_symbol_injective := ge.genv_vars_inj
  invert_find_symbol := invert_find_symbol ge
  find_invert_symbol := find_invert_symbol ge
  public_symbol_exists := public_symbol_exists ge
  find_symbol_below := ge.genv_symb_range
  block_is_volatile_below := block_is_volatile_below ge

@[rocq_alias Genv.add_global]
def add_global {F V : Type} (ge : t F V) (idg : ident × globdef F V) :
    t F V where
  genv_public := ge.genv_public
  genv_symb := PTree.set idg.1 ge.genv_next ge.genv_symb
  genv_defs := PTree.set ge.genv_next idg.2 ge.genv_defs
  genv_next := ge.genv_next.succ
  genv_symb_range := by
    intro id b H
    rw [PTree.gsspec] at H
    by_cases Heq : id = idg.1
    · rw [if_pos Heq] at H
      injection H with H
      subst b
      exact Plt_succ ge.genv_next
    · rw [if_neg Heq] at H
      exact Plt_trans_succ (ge.genv_symb_range id b H)
  genv_defs_range := by
    intro b g H
    rw [PTree.gsspec] at H
    by_cases Heq : b = ge.genv_next
    · rw [if_pos Heq] at H
      subst b
      exact Plt_succ ge.genv_next
    · rw [if_neg Heq] at H
      exact Plt_trans_succ (ge.genv_defs_range b g H)
  genv_vars_inj := by
    intro id1 id2 b H1 H2
    rw [PTree.gsspec] at H1 H2
    by_cases E1 : id1 = idg.1
    · rw [if_pos E1] at H1
      by_cases E2 : id2 = idg.1
      · exact E1.trans E2.symm
      · rw [if_neg E2] at H2
        have Hb : b = ge.genv_next := Option.some.inj H1 |>.symm
        subst b
        exact (Plt_strict ge.genv_next
          (ge.genv_symb_range id2 ge.genv_next H2)).elim
    · rw [if_neg E1] at H1
      by_cases E2 : id2 = idg.1
      · rw [if_pos E2] at H2
        have Hb : b = ge.genv_next := Option.some.inj H2 |>.symm
        subst b
        exact (Plt_strict ge.genv_next
          (ge.genv_symb_range id1 ge.genv_next H1)).elim
      · rw [if_neg E2] at H2
        exact ge.genv_vars_inj id1 id2 b H1 H2

@[rocq_alias Genv.add_globals]
def add_globals {F V : Type} (ge : t F V)
    (gl : List (ident × globdef F V)) : t F V :=
  gl.foldl add_global ge

@[rocq_alias Genv.empty_genv]
def empty_genv {F V : Type} («pub» : List ident) : t F V where
  genv_public := «pub»
  genv_symb := PTree.empty block
  genv_defs := PTree.empty (globdef F V)
  genv_next := Pos.xH
  genv_symb_range := by
    intro id b H
    rw [PTree.gempty] at H
    contradiction
  genv_defs_range := by
    intro b g H
    rw [PTree.gempty] at H
    contradiction
  genv_vars_inj := by
    intro id1 id2 b H
    rw [PTree.gempty] at H
    contradiction

@[rocq_alias Genv.globalenv]
def globalenv {F V : Type} (p : program F V) : t F V :=
  add_globals (empty_genv p.prog_public) p.prog_defs

@[rocq_alias Genv.add_globals_preserves]
theorem add_globals_preserves {F V : Type} (P : t F V → Prop)
    (gl : List (ident × globdef F V)) (ge : t F V)
    (STEP : ∀ ge id g, P ge → (id, g) ∈ gl →
      P (add_global ge (id, g)))
    (BASE : P ge) : P (add_globals ge gl) := by
  induction gl generalizing ge with
  | nil => exact BASE
  | cons hd gl IH =>
      rcases hd with ⟨id, g⟩
      apply IH (add_global ge (id, g))
      · intro ge' id' g' HP HIN
        exact STEP ge' id' g' HP (List.mem_cons_of_mem (id, g) HIN)
      · exact STEP ge id g BASE List.mem_cons_self

@[rocq_alias Genv.add_globals_ensures]
theorem add_globals_ensures {F V : Type} (P : t F V → Prop)
    (id : ident) (g : globdef F V) (gl : List (ident × globdef F V))
    (ge : t F V)
    (STEP : ∀ ge id g, P ge → (id, g) ∈ gl →
      P (add_global ge (id, g)))
    (ENSURE : ∀ ge, P (add_global ge (id, g)))
    (HIN : (id, g) ∈ gl) : P (add_globals ge gl) := by
  induction gl generalizing ge with
  | nil => exact (List.not_mem_nil HIN).elim
  | cons hd gl IH =>
      rcases List.mem_cons.mp HIN with Hhead | Htail
      · cases Hhead
        apply add_globals_preserves P gl (add_global ge (id, g))
        · intro ge' id' g' HP Hmem
          exact STEP ge' id' g' HP (List.mem_cons_of_mem (id, g) Hmem)
        · exact ENSURE ge
      · apply IH (add_global ge hd)
        · intro ge' id' g' HP Hmem
          exact STEP ge' id' g' HP (List.mem_cons_of_mem hd Hmem)
        · exact Htail

@[rocq_alias Genv.advance_next]
def advance_next {F V : Type} (gl : List (ident × globdef F V))
    (x : Pos) : Pos :=
  gl.foldl (fun n _ => Pos.succ n) x

@[rocq_alias Genv.genv_next_add_globals]
theorem genv_next_add_globals {F V : Type}
    (gl : List (ident × globdef F V)) (ge : t F V) :
    (add_globals ge gl).genv_next = advance_next gl ge.genv_next := by
  induction gl generalizing ge with
  | nil => rfl
  | cons g gl IH =>
      change (add_globals (add_global ge g) gl).genv_next =
        advance_next gl (add_global ge g).genv_next
      exact IH (add_global ge g)

@[rocq_alias Genv.genv_public_add_globals]
theorem genv_public_add_globals {F V : Type}
    (gl : List (ident × globdef F V)) (ge : t F V) :
    (add_globals ge gl).genv_public = ge.genv_public := by
  induction gl generalizing ge with
  | nil => rfl
  | cons hd tl IH =>
      change (add_globals (add_global ge hd) tl).genv_public =
        ge.genv_public
      rw [IH]
      rfl

@[rocq_alias Genv.globalenv_public]
theorem globalenv_public {F V : Type} (p : program F V) :
    (globalenv p).genv_public = p.prog_public := by
  unfold globalenv
  rw [genv_public_add_globals]
  rfl

@[rocq_alias Genv.find_def_symbol]
theorem find_def_symbol {F V : Type} (p : program F V)
    (id : ident) (g : globdef F V) :
    PTree.get id (prog_defmap p) = some g ↔
      ∃ b, find_symbol (globalenv p) id = some b ∧
        find_def (globalenv p) b = some g := by
  let P := fun (m : PTree.t (globdef F V)) (ge : t F V) =>
    PTree.get id m = some g ↔
      ∃ b, find_symbol ge id = some b ∧ find_def ge b = some g
  have REC : ∀ (l : List (ident × globdef F V))
      (m : PTree.t (globdef F V)) (ge : t F V),
      P m ge →
        P (l.foldl (fun m idg => PTree.set idg.1 idg.2 m) m)
          (add_globals ge l) := by
    intro l
    induction l with
    | nil =>
        intro m ge H
        exact H
    | cons hd l IH =>
        rcases hd with ⟨id1, g1⟩
        intro m ge H
        apply IH
        unfold P at H ⊢
        unfold find_symbol find_def add_global
        dsimp only
        rw [PTree.gsspec]
        by_cases E : id = id1
        · subst id1
          simp only [if_true]
          constructor
          · intro HG
            have HG1 : g1 = g := Option.some.inj HG
            subst g1
            exact ⟨ge.genv_next,
              PTree.gss id ge.genv_next ge.genv_symb,
              PTree.gss ge.genv_next g ge.genv_defs⟩
          · rintro ⟨b, HB, HG⟩
            rw [PTree.gss] at HB
            have HB' : b = ge.genv_next := Option.some.inj HB.symm
            subst b
            rw [PTree.gss] at HG
            exact HG
        · rw [if_neg E]
          rw [PTree.gso id id1 ge.genv_next ge.genv_symb E]
          rw [H]
          constructor
          · rintro ⟨b, HSYM, HDEF⟩
            have HNE : b ≠ ge.genv_next := by
              intro HEQ
              subst b
              exact Plt_strict ge.genv_next
                (ge.genv_symb_range id ge.genv_next HSYM)
            have HDEF' :
                PTree.get b
                    (PTree.set ge.genv_next g1 ge.genv_defs) = some g := by
              rw [PTree.gso b ge.genv_next g1 ge.genv_defs HNE]
              exact HDEF
            exact ⟨b, HSYM, HDEF'⟩
          · rintro ⟨b, HSYM, HDEF⟩
            have HNE : b ≠ ge.genv_next := by
              intro HEQ
              subst b
              exact Plt_strict ge.genv_next
                (ge.genv_symb_range id ge.genv_next HSYM)
            rw [PTree.gso b ge.genv_next g1 ge.genv_defs HNE] at HDEF
            exact ⟨b, HSYM, HDEF⟩
  change P
    (p.prog_defs.foldl
      (fun m idg => PTree.set idg.1 idg.2 m)
      (PTree.empty (globdef F V)))
    (add_globals (empty_genv p.prog_public) p.prog_defs)
  apply REC
  unfold P find_symbol find_def
  constructor
  · intro H
    rw [PTree.gempty] at H
    contradiction
  · rintro ⟨b, H, _⟩
    dsimp only [empty_genv] at H
    rw [PTree.gempty] at H
    contradiction

@[rocq_alias Genv.find_symbol_exists]
theorem find_symbol_exists {F V : Type} (p : program F V)
    (id : ident) (g : globdef F V) (HIN : (id, g) ∈ p.prog_defs) :
    ∃ b, find_symbol (globalenv p) id = some b := by
  let P := fun ge : t F V => ∃ b, find_symbol ge id = some b
  unfold globalenv
  apply add_globals_ensures P id g p.prog_defs
    (empty_genv p.prog_public)
  · intro ge id' g' HP HMEM
    unfold P at HP ⊢
    rcases HP with ⟨b, HB⟩
    unfold find_symbol at HB
    unfold find_symbol add_global
    dsimp only
    rw [PTree.gsspec]
    by_cases HEQ : id = id'
    · subst id'
      exact ⟨ge.genv_next, by simp⟩
    · exact ⟨b, by simpa [HEQ] using HB⟩
  · intro ge
    unfold P find_symbol add_global
    dsimp only
    exact ⟨ge.genv_next, PTree.gss id ge.genv_next ge.genv_symb⟩
  · exact HIN

@[rocq_alias Genv.find_symbol_inversion]
theorem find_symbol_inversion {F V : Type} (p : program F V)
    (x : ident) (b : block)
    (H : find_symbol (globalenv p) x = some b) :
    x ∈ prog_defs_names p := by
  let P := fun ge : t F V => find_symbol ge x = some b →
    x ∈ prog_defs_names p
  unfold globalenv at H
  apply add_globals_preserves P p.prog_defs
    (empty_genv p.prog_public) at H
  · exact H
  · intro ge id g HP HMEM
    unfold P at HP ⊢
    intro HFIND
    unfold find_symbol add_global at HFIND
    dsimp only at HFIND
    rw [PTree.gsspec] at HFIND
    by_cases HEQ : x = id
    · subst id
      unfold prog_defs_names
      apply List.mem_map.mpr
      exact ⟨(x, g), HMEM, rfl⟩
    · rw [if_neg HEQ] at HFIND
      exact HP HFIND
  · unfold P find_symbol
    dsimp only [empty_genv]
    intro HFIND
    rw [PTree.gempty] at HFIND
    contradiction

@[rocq_alias Genv.find_def_inversion]
theorem find_def_inversion {F V : Type} (p : program F V)
    (b : block) (g : globdef F V)
    (H : find_def (globalenv p) b = some g) :
    ∃ id, (id, g) ∈ p.prog_defs := by
  let P := fun ge : t F V => find_def ge b = some g →
    ∃ id, (id, g) ∈ p.prog_defs
  unfold globalenv at H
  apply add_globals_preserves P p.prog_defs
    (empty_genv p.prog_public) at H
  · exact H
  · intro ge id g' HP HMEM
    unfold P at HP ⊢
    intro HFIND
    unfold find_def add_global at HFIND
    dsimp only at HFIND
    rw [PTree.gsspec] at HFIND
    split at HFIND
    next HEQ =>
      have HG : g' = g := Option.some.inj HFIND
      subst g'
      exact ⟨id, HMEM⟩
    next HNE =>
      exact HP HFIND
  · unfold P find_def
    dsimp only [empty_genv]
    intro HFIND
    rw [PTree.gempty] at HFIND
    contradiction

@[rocq_alias Genv.find_funct_ptr_inversion]
theorem find_funct_ptr_inversion {F V : Type} (p : program F V)
    (b : block) (f : F)
    (H : find_funct_ptr (globalenv p) b = some f) :
    ∃ id, (id, Gfun f) ∈ p.prog_defs := by
  apply find_def_inversion p b (Gfun f)
  exact (find_funct_ptr_iff (globalenv p) b f).mp H

@[rocq_alias Genv.find_funct_inversion]
theorem find_funct_inversion {F V : Type} (p : program F V)
    (v : val) (f : F) (H : find_funct (globalenv p) v = some f) :
    ∃ id, (id, Gfun f) ∈ p.prog_defs := by
  rcases find_funct_inv (globalenv p) v f H with ⟨b, HEQ⟩
  subst v
  rw [find_funct_find_funct_ptr] at H
  exact find_funct_ptr_inversion p b f H

@[rocq_alias Genv.find_funct_ptr_prop]
theorem find_funct_ptr_prop {F V : Type} (P : F → Prop)
    (p : program F V) (b : block) (f : F)
    (HP : ∀ id f, (id, Gfun f) ∈ p.prog_defs → P f)
    (H : find_funct_ptr (globalenv p) b = some f) : P f := by
  rcases find_funct_ptr_inversion p b f H with ⟨id, HIN⟩
  exact HP id f HIN

@[rocq_alias Genv.find_funct_prop]
theorem find_funct_prop {F V : Type} (P : F → Prop)
    (p : program F V) (v : val) (f : F)
    (HP : ∀ id f, (id, Gfun f) ∈ p.prog_defs → P f)
    (H : find_funct (globalenv p) v = some f) : P f := by
  rcases find_funct_inversion p v f H with ⟨id, HIN⟩
  exact HP id f HIN

@[rocq_alias Genv.store_init_data]
noncomputable def store_init_data {F V : Type} (ge : t F V) (m : mem) (b : block)
    (p : _root_.Int) : init_data → Option mem
  | Init_int8 n => Mem.store Mint8unsigned m b p (Vint n)
  | Init_int16 n => Mem.store Mint16unsigned m b p (Vint n)
  | Init_int32 n => Mem.store Mint32 m b p (Vint n)
  | Init_int64 n => Mem.store Mint64 m b p (Vlong n)
  | Init_float32 n => Mem.store Mfloat32 m b p (Vsingle n)
  | Init_float64 n => Mem.store Mfloat64 m b p (Vfloat n)
  | Init_addrof symb ofs =>
      match find_symbol ge symb with
      | none => none
      | some b' => Mem.store Mptr m b p (Vptr b' ofs)
  | Init_space _ => some m

@[rocq_alias Genv.store_init_data_list]
noncomputable def store_init_data_list {F V : Type} (ge : t F V) :
    mem → block → _root_.Int → List init_data → Option mem
  | m, _, _, [] => some m
  | m, b, p, i :: il =>
      match store_init_data ge m b p i with
      | none => none
      | some m' => store_init_data_list ge m' b (p + init_data_size i) il

@[rocq_alias Genv.perm_globvar]
def perm_globvar {V : Type} (gv : globvar V) : permission :=
  if gv.gvar_volatile then Nonempty
  else if gv.gvar_readonly then Readable
  else Writable

@[rocq_alias Genv.alloc_global]
noncomputable def alloc_global {F V : Type} (ge : t F V) (m : mem)
    (idg : ident × globdef F V) : Option mem :=
  match idg.2 with
  | Gfun _ =>
      let (m1, b) := Mem.alloc m 0 1
      Mem.drop_perm m1 b 0 1 Nonempty
  | Gvar v =>
      let init := v.gvar_init
      let sz := init_data_list_size init
      let (m1, b) := Mem.alloc m 0 sz
      match store_zeros m1 b 0 sz with
      | none => none
      | some m2 =>
          match store_init_data_list ge m2 b 0 init with
          | none => none
          | some m3 => Mem.drop_perm m3 b 0 sz (perm_globvar v)

@[rocq_alias Genv.alloc_globals]
noncomputable def alloc_globals {F V : Type} (ge : t F V) :
    mem → List (ident × globdef F V) → Option mem
  | m, [] => some m
  | m, g :: gl =>
      match alloc_global ge m g with
      | none => none
      | some m' => alloc_globals ge m' gl

@[rocq_alias Genv.non_static_glob]
def non_static_glob {F V : Type} (ge : t F V) : List ident → List block
  | [] => []
  | id :: ids =>
      if public_symbol ge id then
        match find_symbol ge id with
        | some b => b :: non_static_glob ge ids
        | none => non_static_glob ge ids
      else
        non_static_glob ge ids

@[rocq_alias Genv.capture_init_mem]
inductive capture_init_mem (m : mem) (blks : List block) : mem → Prop where
  | capture_init_mem_intro (addrs : List _root_.Int) (m' : mem)
      (CAP : Mem.capture_list m blks addrs m') :
      capture_init_mem m blks m'

export capture_init_mem (capture_init_mem_intro)

@[rocq_alias Genv.init_mem]
noncomputable def init_mem {F V : Type} (p : program F V) : Option mem :=
  alloc_globals (globalenv p) Mem.empty p.prog_defs

@[rocq_alias Genv.init_data_alignment]
def init_data_alignment : init_data → _root_.Int
  | Init_int8 _ => 1
  | Init_int16 _ => 2
  | Init_int32 _ => 4
  | Init_int64 _ => 8
  | Init_float32 _ => 4
  | Init_float64 _ => 4
  | Init_addrof _ _ => if Archi.ptr64 then 8 else 4
  | Init_space _ => 1

@[rocq_alias Genv.init_data_list_aligned]
def init_data_list_aligned : _root_.Int → List init_data → Prop
  | _, [] => True
  | p, i :: il =>
      init_data_alignment i ∣ p ∧
        init_data_list_aligned (p + init_data_size i) il

@[rocq_alias Genv.init_data_size_addrof]
theorem init_data_size_addrof (id : ident) (ofs : ptrofs) :
    init_data_size (Init_addrof id ofs) = size_chunk Mptr := by
  simp [init_data_size, Mptr, size_chunk, Archi.ptr64]

private theorem store_zeros_nat_perm
    (m : mem) (b : block) (p : _root_.Int) (n : Nat) (m' : mem)
    (STORE : store_zeros_nat m b p n = some m')
    (k : perm_kind) (prm : permission) (b' : block) (q : _root_.Int) :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  induction n generalizing m p m' with
  | zero =>
      simp only [store_zeros_nat, Option.some.injEq] at STORE
      subst m'
      rfl
  | succ n ih =>
      simp only [store_zeros_nat] at STORE
      cases Hstore : Mem.store Mint8unsigned m b p Vzero with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          have IH := ih m1 (p + 1) m' STORE
          constructor
          · intro HP
            exact IH.mp (Mem.perm_store_1 Mint8unsigned m b p Vzero m1
              Hstore b' q k prm HP)
          · intro HP
            exact Mem.perm_store_2 Mint8unsigned m b p Vzero m1 Hstore
              b' q k prm (IH.mpr HP)

@[rocq_alias Genv.store_zeros_perm]
theorem store_zeros_perm
    (k : perm_kind) (prm : permission) (b' : block) (q : _root_.Int)
    (m : mem) (b : block) (p n : _root_.Int) (m' : mem)
    (STORE : store_zeros m b p n = some m') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  exact store_zeros_nat_perm m b p n.toNat m' STORE k prm b' q

private theorem store_zeros_nat_nextblock (m : mem) (b : block)
    (p : _root_.Int) (n : Nat) (m' : mem)
    (STORE : store_zeros_nat m b p n = some m') :
    m'.nextblock = m.nextblock := by
  induction n generalizing m p m' with
  | zero =>
      simp only [store_zeros_nat, Option.some.injEq] at STORE
      subst m'
      rfl
  | succ n ih =>
      simp only [store_zeros_nat] at STORE
      cases Hstore : Mem.store Mint8unsigned m b p Vzero with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          exact (ih m1 (p + 1) m' STORE).trans
            (Mem.nextblock_store Mint8unsigned m b p Vzero m1 Hstore)

@[rocq_alias Genv.store_zeros_nextblock]
theorem store_zeros_nextblock (m : mem) (b : block) (p n : _root_.Int)
    (m' : mem) (STORE : store_zeros m b p n = some m') :
    m'.nextblock = m.nextblock := by
  exact store_zeros_nat_nextblock m b p n.toNat m' STORE

@[rocq_alias Genv.store_init_data_list_nextblock]
theorem store_init_data_list_nextblock {F V : Type} (ge : t F V)
    (idl : List init_data) (b : block) (m : mem) (p : _root_.Int) (m' : mem)
    (STORE : store_init_data_list ge m b p idl = some m') :
    m'.nextblock = m.nextblock := by
  induction idl generalizing m p m' with
  | nil =>
      simp only [store_init_data_list, Option.some.injEq] at STORE
      subst m'
      rfl
  | cons i idl IH =>
      simp only [store_init_data_list] at STORE
      cases Hstore : store_init_data ge m b p i with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore] at STORE
          have Htail := IH m1 (p + init_data_size i) m' STORE
          have Hhead : m1.nextblock = m.nextblock := by
            cases i with
            | Init_int8 n =>
                exact Mem.nextblock_store Mint8unsigned m b p (Vint n) m1 Hstore
            | Init_int16 n =>
                exact Mem.nextblock_store Mint16unsigned m b p (Vint n) m1 Hstore
            | Init_int32 n =>
                exact Mem.nextblock_store Mint32 m b p (Vint n) m1 Hstore
            | Init_int64 n =>
                exact Mem.nextblock_store Mint64 m b p (Vlong n) m1 Hstore
            | Init_float32 n =>
                exact Mem.nextblock_store Mfloat32 m b p (Vsingle n) m1 Hstore
            | Init_float64 n =>
                exact Mem.nextblock_store Mfloat64 m b p (Vfloat n) m1 Hstore
            | Init_space n =>
                simp only [store_init_data, Option.some.injEq] at Hstore
                subst m1
                rfl
            | Init_addrof symb ofs =>
                simp only [store_init_data] at Hstore
                cases Hsym : find_symbol ge symb with
                | none => simp [Hsym] at Hstore
                | some b' =>
                    rw [Hsym] at Hstore
                    exact Mem.nextblock_store Mptr m b p (Vptr b' ofs) m1 Hstore
          exact Htail.trans Hhead

@[rocq_alias Genv.alloc_global_nextblock]
theorem alloc_global_nextblock {F V : Type} (ge : t F V)
    (g : ident × globdef F V) (m m' : mem)
    (ALLOC : alloc_global ge m g = some m') :
    m'.nextblock = Pos.succ m.nextblock := by
  rcases g with ⟨id, gd⟩
  cases gd with
  | Gfun f =>
      rcases Halloc : Mem.alloc m 0 1 with ⟨m1, b⟩
      simp only [alloc_global, Halloc] at ALLOC
      exact (Mem.nextblock_drop m1 b 0 1 Nonempty m' ALLOC).trans
        (Mem.nextblock_alloc m 0 1 m1 b Halloc)
  | Gvar v =>
      rcases Halloc : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
        ⟨m1, b⟩
      cases Hzeros : store_zeros m1 b 0
          (init_data_list_size v.gvar_init) with
      | none => simp [alloc_global, Halloc, Hzeros] at ALLOC
      | some m2 =>
          cases Hinit : store_init_data_list ge m2 b 0 v.gvar_init with
          | none => simp [alloc_global, Halloc, Hzeros, Hinit] at ALLOC
          | some m3 =>
              simp only [alloc_global, Halloc, Hzeros, Hinit] at ALLOC
              exact (Mem.nextblock_drop m3 b 0
                (init_data_list_size v.gvar_init) (perm_globvar v) m' ALLOC).trans
                ((store_init_data_list_nextblock ge v.gvar_init b m2 0 m3 Hinit).trans
                  ((store_zeros_nextblock m1 b 0
                    (init_data_list_size v.gvar_init) m2 Hzeros).trans
                    (Mem.nextblock_alloc m 0
                      (init_data_list_size v.gvar_init) m1 b Halloc)))

@[rocq_alias Genv.alloc_globals_nextblock]
theorem alloc_globals_nextblock {F V : Type} (ge : t F V)
    (gl : List (ident × globdef F V)) (m m' : mem)
    (ALLOC : alloc_globals ge m gl = some m') :
    m'.nextblock = advance_next gl m.nextblock := by
  induction gl generalizing m m' with
  | nil =>
      simp only [alloc_globals, Option.some.injEq] at ALLOC
      subst m'
      rfl
  | cons g gl IH =>
      simp only [alloc_globals] at ALLOC
      cases Hglobal : alloc_global ge m g with
      | none => simp [Hglobal] at ALLOC
      | some m1 =>
          simp only [Hglobal] at ALLOC
          calc
            m'.nextblock = advance_next gl m1.nextblock := IH m1 m' ALLOC
            _ = advance_next gl (Pos.succ m.nextblock) := by
              rw [alloc_global_nextblock ge g m m1 Hglobal]
            _ = advance_next (g :: gl) m.nextblock := rfl

@[rocq_alias Genv.store_init_data_perm]
theorem store_init_data_perm {F V : Type} (ge : t F V)
    (k : perm_kind) (prm : permission) (b' : block) (q : _root_.Int)
    (i : init_data) (b : block) (m : mem) (p : _root_.Int) (m' : mem)
    (STORE : store_init_data ge m b p i = some m') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  have store_perm : ∀ (chunk : memory_chunk) (v : val),
      Mem.store chunk m b p v = some m' →
        (Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm) := by
    intro chunk v Hstore
    constructor
    · exact Mem.perm_store_1 chunk m b p v m' Hstore b' q k prm
    · exact Mem.perm_store_2 chunk m b p v m' Hstore b' q k prm
  cases i with
  | Init_int8 n => exact store_perm Mint8unsigned (Vint n) STORE
  | Init_int16 n => exact store_perm Mint16unsigned (Vint n) STORE
  | Init_int32 n => exact store_perm Mint32 (Vint n) STORE
  | Init_int64 n => exact store_perm Mint64 (Vlong n) STORE
  | Init_float32 n => exact store_perm Mfloat32 (Vsingle n) STORE
  | Init_float64 n => exact store_perm Mfloat64 (Vfloat n) STORE
  | Init_space n =>
      simp only [store_init_data, Option.some.injEq] at STORE
      subst m'
      rfl
  | Init_addrof symb ofs =>
      simp only [store_init_data] at STORE
      cases Hsym : find_symbol ge symb with
      | none => simp [Hsym] at STORE
      | some b0 =>
          rw [Hsym] at STORE
          exact store_perm Mptr (Vptr b0 ofs) STORE

@[rocq_alias Genv.store_init_data_list_perm]
theorem store_init_data_list_perm {F V : Type} (ge : t F V)
    (k : perm_kind) (prm : permission) (b' : block) (q : _root_.Int)
    (idl : List init_data) (b : block) (m : mem) (p : _root_.Int) (m' : mem)
    (STORE : store_init_data_list ge m b p idl = some m') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  induction idl generalizing m p m' with
  | nil =>
      simp only [store_init_data_list, Option.some.injEq] at STORE
      subst m'
      rfl
  | cons i idl IH =>
      simp only [store_init_data_list] at STORE
      cases Hstore : store_init_data ge m b p i with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore] at STORE
          exact Iff.trans
            (store_init_data_perm ge k prm b' q i b m p m1 Hstore)
            (IH m1 (p + init_data_size i) m' STORE)

@[rocq_alias Genv.alloc_global_perm]
theorem alloc_global_perm {F V : Type} (ge : t F V)
    (k : perm_kind) (prm : permission) (b' : block) (q : _root_.Int)
    (idg : ident × globdef F V) (m m' : mem)
    (ALLOC : alloc_global ge m idg = some m')
    (VALID : Mem.valid_block m b') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  rcases idg with ⟨id, gd⟩
  cases gd with
  | Gfun f =>
      rcases Halloc : Mem.alloc m 0 1 with ⟨m1, b⟩
      simp only [alloc_global, Halloc] at ALLOC
      have HNE : b' ≠ b := Mem.valid_not_valid_diff m b' b VALID
        (Mem.fresh_block_alloc m 0 1 m1 b Halloc)
      constructor
      · intro HP
        apply Mem.perm_drop_3 m1 b 0 1 Nonempty m' ALLOC
          b' q k prm (Or.inl HNE)
        exact Mem.perm_alloc_1 m 0 1 m1 b Halloc b' q k prm HP
      · intro HP
        apply Mem.perm_alloc_4 m 0 1 m1 b Halloc b' q k prm
        · exact Mem.perm_drop_4 m1 b 0 1 Nonempty m' ALLOC b' q k prm HP
        · exact HNE
  | Gvar v =>
      let sz := init_data_list_size v.gvar_init
      rcases Halloc : Mem.alloc m 0 sz with ⟨m1, b⟩
      cases Hzeros : store_zeros m1 b 0 sz with
      | none => simp [alloc_global, sz, Halloc, Hzeros] at ALLOC
      | some m2 =>
          cases Hinit : store_init_data_list ge m2 b 0 v.gvar_init with
          | none => simp [alloc_global, sz, Halloc, Hzeros, Hinit] at ALLOC
          | some m3 =>
              simp only [alloc_global, sz, Halloc, Hzeros, Hinit] at ALLOC
              have HNE : b' ≠ b := Mem.valid_not_valid_diff m b' b VALID
                (Mem.fresh_block_alloc m 0 sz m1 b Halloc)
              constructor
              · intro HP
                apply Mem.perm_drop_3 m3 b 0 sz (perm_globvar v) m' ALLOC
                  b' q k prm (Or.inl HNE)
                apply (store_init_data_list_perm ge k prm b' q v.gvar_init
                  b m2 0 m3 Hinit).mp
                apply (store_zeros_perm k prm b' q m1 b 0 sz m2 Hzeros).mp
                exact Mem.perm_alloc_1 m 0 sz m1 b Halloc b' q k prm HP
              · intro HP
                apply Mem.perm_alloc_4 m 0 sz m1 b Halloc b' q k prm
                · apply (store_zeros_perm k prm b' q m1 b 0 sz m2 Hzeros).mpr
                  apply (store_init_data_list_perm ge k prm b' q v.gvar_init
                    b m2 0 m3 Hinit).mpr
                  exact Mem.perm_drop_4 m3 b 0 sz (perm_globvar v) m'
                    ALLOC b' q k prm HP
                · exact HNE

@[rocq_alias Genv.alloc_globals_perm]
theorem alloc_globals_perm {F V : Type} (ge : t F V)
    (k : perm_kind) (prm : permission) (b' : block) (q : _root_.Int)
    (gl : List (ident × globdef F V)) (m m' : mem)
    (ALLOC : alloc_globals ge m gl = some m')
    (VALID : Mem.valid_block m b') :
    Mem.perm m b' q k prm ↔ Mem.perm m' b' q k prm := by
  induction gl generalizing m m' with
  | nil =>
      simp only [alloc_globals, Option.some.injEq] at ALLOC
      subst m'
      rfl
  | cons g gl IH =>
      simp only [alloc_globals] at ALLOC
      cases Hglobal : alloc_global ge m g with
      | none => simp [Hglobal] at ALLOC
      | some m1 =>
          simp only [Hglobal] at ALLOC
          have VALID1 : Mem.valid_block m1 b' := by
            unfold Mem.valid_block Plt at VALID ⊢
            rw [alloc_global_nextblock ge g m m1 Hglobal]
            exact Plt_trans_succ VALID
          exact Iff.trans
            (alloc_global_perm ge k prm b' q g m m1 Hglobal VALID)
            (IH m1 m' ALLOC VALID1)

private theorem store_zeros_nat_unchanged
    (P : block → _root_.Int → Prop) (m : mem) (b : block)
    (p : _root_.Int) (n : Nat) (m' : mem)
    (STORE : store_zeros_nat m b p n = some m')
    (OUT : ∀ i, p ≤ i → i < p + _root_.Int.ofNat n → ¬P b i) :
    Mem.unchanged_on P m m' := by
  induction n generalizing m p m' with
  | zero =>
      simp only [store_zeros_nat, Option.some.injEq] at STORE
      subst m'
      exact Mem.unchanged_on_refl P m
  | succ n IH =>
      simp only [store_zeros_nat] at STORE
      cases Hstore : Mem.store Mint8unsigned m b p Vzero with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          have Hfirst : Mem.unchanged_on P m m1 := by
            apply Mem.store_unchanged_on P Mint8unsigned m b p Vzero m1 Hstore
            intro i Hlo Hhi
            apply OUT i Hlo
            simp only [size_chunk] at Hhi
            simp only [Int.ofNat_eq_natCast, Nat.cast_succ]
            omega
          have Htail : Mem.unchanged_on P m1 m' := by
            apply IH m1 (p + 1) m' STORE
            intro i Hlo Hhi
            apply OUT i
            · omega
            · simp only [Int.ofNat_eq_natCast, Nat.cast_succ] at Hhi ⊢
              omega
          exact Mem.unchanged_on_trans P m m1 m' Hfirst Htail

@[rocq_alias Genv.store_zeros_unchanged]
theorem store_zeros_unchanged (P : block → _root_.Int → Prop)
    (m : mem) (b : block) (p n : _root_.Int) (m' : mem)
    (STORE : store_zeros m b p n = some m')
    (OUT : ∀ i, p ≤ i → i < p + n → ¬P b i) :
    Mem.unchanged_on P m m' := by
  apply store_zeros_nat_unchanged P m b p n.toNat m' STORE
  intro i Hlo Hhi
  by_cases Hn : 0 ≤ n
  · have Hconv : _root_.Int.ofNat n.toNat = n := Int.toNat_of_nonneg Hn
    rw [Hconv] at Hhi
    exact OUT i Hlo Hhi
  · have Hn' : n ≤ 0 := le_of_not_ge Hn
    have Hto : n.toNat = 0 := Int.toNat_of_nonpos Hn'
    rw [Hto] at Hhi
    simp only [Int.ofNat_eq_natCast, Nat.cast_zero, add_zero] at Hhi
    omega

@[rocq_alias Genv.store_init_data_unchanged]
theorem store_init_data_unchanged {F V : Type} (ge : t F V)
    (P : block → _root_.Int → Prop) (b : block) (i : init_data)
    (m : mem) (p : _root_.Int) (m' : mem)
    (STORE : store_init_data ge m b p i = some m')
    (OUT : ∀ ofs, p ≤ ofs → ofs < p + init_data_size i → ¬P b ofs) :
    Mem.unchanged_on P m m' := by
  cases i with
  | Init_int8 n =>
      apply Mem.store_unchanged_on P Mint8unsigned m b p (Vint n) m' STORE
      intro ofs Hlo Hhi
      exact OUT ofs Hlo Hhi
  | Init_int16 n =>
      apply Mem.store_unchanged_on P Mint16unsigned m b p (Vint n) m' STORE
      intro ofs Hlo Hhi
      exact OUT ofs Hlo Hhi
  | Init_int32 n =>
      apply Mem.store_unchanged_on P Mint32 m b p (Vint n) m' STORE
      intro ofs Hlo Hhi
      exact OUT ofs Hlo Hhi
  | Init_int64 n =>
      apply Mem.store_unchanged_on P Mint64 m b p (Vlong n) m' STORE
      intro ofs Hlo Hhi
      exact OUT ofs Hlo Hhi
  | Init_float32 n =>
      apply Mem.store_unchanged_on P Mfloat32 m b p (Vsingle n) m' STORE
      intro ofs Hlo Hhi
      exact OUT ofs Hlo Hhi
  | Init_float64 n =>
      apply Mem.store_unchanged_on P Mfloat64 m b p (Vfloat n) m' STORE
      intro ofs Hlo Hhi
      exact OUT ofs Hlo Hhi
  | Init_space n =>
      simp only [store_init_data, Option.some.injEq] at STORE
      subst m'
      exact Mem.unchanged_on_refl P m
  | Init_addrof symb ofs =>
      simp only [store_init_data] at STORE
      cases Hsym : find_symbol ge symb with
      | none => simp [Hsym] at STORE
      | some b0 =>
          rw [Hsym] at STORE
          apply Mem.store_unchanged_on P Mptr m b p (Vptr b0 ofs) m' STORE
          intro q Hlo Hhi
          apply OUT q Hlo
          rw [init_data_size_addrof]
          exact Hhi

@[rocq_alias Genv.store_init_data_list_unchanged]
theorem store_init_data_list_unchanged {F V : Type} (ge : t F V)
    (P : block → _root_.Int → Prop) (b : block) (il : List init_data)
    (m : mem) (p : _root_.Int) (m' : mem)
    (STORE : store_init_data_list ge m b p il = some m')
    (OUT : ∀ ofs, p ≤ ofs → ¬P b ofs) : Mem.unchanged_on P m m' := by
  induction il generalizing m p m' with
  | nil =>
      simp only [store_init_data_list, Option.some.injEq] at STORE
      subst m'
      exact Mem.unchanged_on_refl P m
  | cons i il IH =>
      simp only [store_init_data_list] at STORE
      cases Hstore : store_init_data ge m b p i with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore] at STORE
          have Hfirst : Mem.unchanged_on P m m1 := by
            apply store_init_data_unchanged ge P b i m p m1 Hstore
            intro ofs Hlo Hhi
            exact OUT ofs Hlo
          have Htail : Mem.unchanged_on P m1 m' := by
            apply IH m1 (p + init_data_size i) m' STORE
            intro ofs Hlo
            apply OUT ofs
            have HPOS := init_data_size_pos i
            omega
          exact Mem.unchanged_on_trans P m m1 m' Hfirst Htail

@[rocq_alias Genv.alloc_global_unchanged]
theorem alloc_global_unchanged {F V : Type} (ge : t F V)
    (P : block → _root_.Int → Prop) (m : mem) (id : ident)
    (g : globdef F V) (m' : mem)
    (ALLOC : alloc_global ge m (id, g) = some m') :
    Mem.unchanged_on P m m' := by
  cases g with
  | Gfun f =>
      rcases Halloc : Mem.alloc m 0 1 with ⟨m1, b⟩
      simp only [alloc_global, Halloc] at ALLOC
      let Q : block → _root_.Int → Prop := fun b' _ => b' ≠ b
      have Ualloc : Mem.unchanged_on Q m m1 :=
        Mem.alloc_unchanged_on Q m 0 1 m1 b Halloc
      have Udrop : Mem.unchanged_on Q m1 m' := by
        apply Mem.drop_perm_unchanged_on Q m1 b 0 1 Nonempty m' ALLOC
        intro ofs Hlo Hhi HQ
        exact HQ rfl
      apply Mem.unchanged_on_implies Q P m m'
        (Mem.unchanged_on_trans Q m m1 m' Ualloc Udrop)
      intro b' ofs HP VALID
      exact Mem.valid_not_valid_diff m b' b VALID
        (Mem.fresh_block_alloc m 0 1 m1 b Halloc)
  | Gvar v =>
      let sz := init_data_list_size v.gvar_init
      rcases Halloc : Mem.alloc m 0 sz with ⟨m1, b⟩
      cases Hzeros : store_zeros m1 b 0 sz with
      | none => simp [alloc_global, sz, Halloc, Hzeros] at ALLOC
      | some m2 =>
          cases Hinit : store_init_data_list ge m2 b 0 v.gvar_init with
          | none => simp [alloc_global, sz, Halloc, Hzeros, Hinit] at ALLOC
          | some m3 =>
              simp only [alloc_global, sz, Halloc, Hzeros, Hinit] at ALLOC
              let Q : block → _root_.Int → Prop := fun b' _ => b' ≠ b
              have Ualloc : Mem.unchanged_on Q m m1 :=
                Mem.alloc_unchanged_on Q m 0 sz m1 b Halloc
              have Uzeros : Mem.unchanged_on Q m1 m2 := by
                apply store_zeros_unchanged Q m1 b 0 sz m2 Hzeros
                intro ofs Hlo Hhi HQ
                exact HQ rfl
              have Uinit : Mem.unchanged_on Q m2 m3 := by
                apply store_init_data_list_unchanged ge Q b v.gvar_init
                  m2 0 m3 Hinit
                intro ofs Hlo HQ
                exact HQ rfl
              have Udrop : Mem.unchanged_on Q m3 m' := by
                apply Mem.drop_perm_unchanged_on Q m3 b 0 sz
                  (perm_globvar v) m' ALLOC
                intro ofs Hlo Hhi HQ
                exact HQ rfl
              have Uall : Mem.unchanged_on Q m m' :=
                Mem.unchanged_on_trans Q m m3 m'
                  (Mem.unchanged_on_trans Q m m2 m3
                    (Mem.unchanged_on_trans Q m m1 m2 Ualloc Uzeros) Uinit)
                  Udrop
              apply Mem.unchanged_on_implies Q P m m' Uall
              intro b' ofs HP VALID
              exact Mem.valid_not_valid_diff m b' b VALID
                (Mem.fresh_block_alloc m 0 sz m1 b Halloc)

@[rocq_alias Genv.alloc_globals_unchanged]
theorem alloc_globals_unchanged {F V : Type} (ge : t F V)
    (P : block → _root_.Int → Prop) (gl : List (ident × globdef F V))
    (m m' : mem) (ALLOC : alloc_globals ge m gl = some m') :
    Mem.unchanged_on P m m' := by
  induction gl generalizing m m' with
  | nil =>
      simp only [alloc_globals, Option.some.injEq] at ALLOC
      subst m'
      exact Mem.unchanged_on_refl P m
  | cons idg gl IH =>
      simp only [alloc_globals] at ALLOC
      cases Hglobal : alloc_global ge m idg with
      | none => simp [Hglobal] at ALLOC
      | some m1 =>
          simp only [Hglobal] at ALLOC
          rcases idg with ⟨id, g⟩
          exact Mem.unchanged_on_trans P m m1 m'
            (alloc_global_unchanged ge P m id g m1 Hglobal)
            (IH m1 m' ALLOC)

private theorem store_zeros_nat_exists
    (m : mem) (b : block) (p : _root_.Int) (n : Nat)
    (PERM : Mem.range_perm m b p (p + Int.ofNat n) Cur Writable) :
    ∃ m', store_zeros_nat m b p n = some m' := by
  induction n generalizing m p with
  | zero => exact ⟨m, rfl⟩
  | succ n ih =>
      have Hvalid : Mem.valid_access m Mint8unsigned b p Writable := by
        constructor
        · intro ofs Hlo Hhi
          apply PERM ofs Hlo
          simp only [size_chunk] at Hhi
          simp only [Int.ofNat_eq_coe, Nat.cast_succ]
          omega
        · simp [align_chunk]
      obtain ⟨m1, Hstore⟩ :=
        Mem.valid_access_store m Mint8unsigned b p Vzero Hvalid
      have Hperm : Mem.range_perm m1 b (p + 1)
          ((p + 1) + Int.ofNat n) Cur Writable := by
        intro ofs Hlo Hhi
        apply Mem.perm_store_1 Mint8unsigned m b p Vzero m1 Hstore
        apply PERM ofs
        · omega
        · simp only [Int.ofNat_eq_coe, Nat.cast_succ] at PERM Hhi ⊢
          omega
      obtain ⟨m2, Hrec⟩ := ih m1 (p + 1) Hperm
      refine ⟨m2, ?_⟩
      simp only [store_zeros_nat, Hstore, Option.bind_some, Hrec]

@[rocq_alias Genv.store_zeros_exists]
theorem store_zeros_exists (m : mem) (b : block) (p n : _root_.Int)
    (PERM : Mem.range_perm m b p (p + n) Cur Writable) :
    ∃ m', store_zeros m b p n = some m' := by
  unfold store_zeros
  apply store_zeros_nat_exists
  intro ofs Hlo Hhi
  by_cases Hn : 0 ≤ n
  · apply PERM ofs Hlo
    rw [Int.ofNat_eq_coe, Int.toNat_of_nonneg Hn] at Hhi
    exact Hhi
  · have Hn' : n ≤ 0 := le_of_not_ge Hn
    rw [Int.toNat_of_nonpos Hn'] at Hhi
    simp only [Int.ofNat_eq_coe, Nat.cast_zero, add_zero] at Hhi
    omega

@[rocq_alias Genv.store_init_data_aligned]
theorem store_init_data_aligned {F V : Type} (ge : t F V)
    (m : mem) (b : block) (p : _root_.Int) (i : init_data) (m' : mem)
    (STORE : store_init_data ge m b p i = some m') :
    init_data_alignment i ∣ p := by
  have STORE_ALIGNED : ∀ chunk v,
      Mem.store chunk m b p v = some m' →
      align_chunk chunk = init_data_alignment i →
      init_data_alignment i ∣ p := by
    intro chunk v HSTORE ALIGN
    have VALID := Mem.store_valid_access_3 chunk m b p v m' HSTORE
    rw [← ALIGN]
    exact VALID.2
  cases i with
  | Init_int8 n =>
      exact STORE_ALIGNED Mint8unsigned (Vint n) STORE rfl
  | Init_int16 n =>
      exact STORE_ALIGNED Mint16unsigned (Vint n) STORE rfl
  | Init_int32 n =>
      exact STORE_ALIGNED Mint32 (Vint n) STORE rfl
  | Init_int64 n =>
      exact STORE_ALIGNED Mint64 (Vlong n) STORE rfl
  | Init_float32 n =>
      exact STORE_ALIGNED Mfloat32 (Vsingle n) STORE rfl
  | Init_float64 n =>
      exact STORE_ALIGNED Mfloat64 (Vfloat n) STORE rfl
  | Init_space n => exact one_dvd p
  | Init_addrof id ofs =>
      simp only [store_init_data] at STORE
      cases SYMBOL : find_symbol ge id with
      | none =>
          simp only [SYMBOL] at STORE
          cases STORE
      | some b' =>
          simp only [SYMBOL] at STORE
          apply STORE_ALIGNED Mptr (Vptr b' ofs) STORE
          simp [Mptr, align_chunk, init_data_alignment, Archi.ptr64]

@[rocq_alias Genv.store_init_data_list_aligned]
theorem store_init_data_list_aligned {F V : Type} (ge : t F V)
    (b : block) (il : List init_data) (m : mem) (p : _root_.Int)
    (m' : mem) (STORE : store_init_data_list ge m b p il = some m') :
    init_data_list_aligned p il := by
  induction il generalizing m p m' with
  | nil => trivial
  | cons i il IH =>
      simp only [store_init_data_list] at STORE
      cases HEAD : store_init_data ge m b p i with
      | none =>
          simp only [HEAD] at STORE
          cases STORE
      | some m1 =>
          simp only [HEAD] at STORE
          constructor
          · exact store_init_data_aligned ge m b p i m1 HEAD
          · exact IH m1 (p + init_data_size i) m' STORE

@[rocq_alias Genv.store_init_data_list_free_idents]
theorem store_init_data_list_free_idents {F V : Type} (ge : t F V)
    (b : block) (id : ident) (ofs : ptrofs) (il : List init_data)
    (m : mem) (p : _root_.Int) (m' : mem)
    (STORE : store_init_data_list ge m b p il = some m')
    (MEMBER : Init_addrof id ofs ∈ il) :
    ∃ b', find_symbol ge id = some b' := by
  induction il generalizing m p m' with
  | nil => contradiction
  | cons i il IH =>
      simp only [store_init_data_list] at STORE
      cases HEAD : store_init_data ge m b p i with
      | none =>
          simp only [HEAD] at STORE
          cases STORE
      | some m1 =>
          simp only [HEAD] at STORE
          rcases List.mem_cons.mp MEMBER with EQUAL | MEMBER
          · subst i
            simp only [store_init_data] at HEAD
            cases SYMBOL : find_symbol ge id with
            | none =>
                simp only [SYMBOL] at HEAD
                cases HEAD
            | some b' => exact ⟨b', rfl⟩
          · exact IH m1 (p + init_data_size i) m' STORE MEMBER

@[rocq_alias Genv.init_mem_inversion]
theorem init_mem_inversion {F V : Type} (p : program F V) (m : mem)
    (id : ident) (v : globvar V) (INIT : init_mem p = some m)
    (MEMBER : (id, Gvar v) ∈ p.prog_defs) :
    init_data_list_aligned 0 v.gvar_init ∧
      ∀ i o, Init_addrof i o ∈ v.gvar_init →
        ∃ b, find_symbol (globalenv p) i = some b := by
  have AUX : ∀ (defs : List (ident × globdef F V)) (m0 m' : mem),
      alloc_globals (globalenv p) m0 defs = some m' →
      (id, Gvar v) ∈ defs →
      init_data_list_aligned 0 v.gvar_init ∧
        ∀ i o, Init_addrof i o ∈ v.gvar_init →
          ∃ b, find_symbol (globalenv p) i = some b := by
    intro defs
    induction defs with
    | nil =>
        intro m0 m' _ALLOC MEMBER
        contradiction
    | cons idg defs IH =>
        intro m0 m' ALLOC MEMBER
        simp only [alloc_globals] at ALLOC
        cases HEAD : alloc_global (globalenv p) m0 idg with
        | none =>
            simp only [HEAD] at ALLOC
            cases ALLOC
        | some m1 =>
            simp only [HEAD] at ALLOC
            rcases List.mem_cons.mp MEMBER with EQUAL | MEMBER
            · have IDG : idg = (id, Gvar v) := EQUAL.symm
              subst idg
              simp only [alloc_global] at HEAD
              cases ALLOC_MEM : Mem.alloc m0 0
                  (init_data_list_size v.gvar_init) with
              | mk mAlloc b =>
                  simp only [ALLOC_MEM] at HEAD
                  cases ZEROS : store_zeros mAlloc b 0
                      (init_data_list_size v.gvar_init) with
                  | none =>
                      simp only [ZEROS] at HEAD
                      cases HEAD
                  | some mZero =>
                      simp only [ZEROS] at HEAD
                      cases DATA : store_init_data_list (globalenv p) mZero b
                          0 v.gvar_init with
                      | none =>
                          simp only [DATA] at HEAD
                          cases HEAD
                      | some mData =>
                          simp only [DATA] at HEAD
                          constructor
                          · exact store_init_data_list_aligned
                              (globalenv p) b v.gvar_init mZero 0 mData DATA
                          · intro i o IN
                            exact store_init_data_list_free_idents
                              (globalenv p) b i o v.gvar_init mZero 0 mData
                              DATA IN
            · exact IH m1 m' ALLOC MEMBER
  apply AUX p.prog_defs Mem.empty m
  · exact INIT
  · exact MEMBER

@[rocq_alias Genv.store_init_data_exists]
theorem store_init_data_exists {F V : Type} (ge : t F V)
    (m : mem) (b : block) (p : _root_.Int) (i : init_data)
    (PERM : Mem.range_perm m b p (p + init_data_size i) Cur Writable)
    (ALIGNED : init_data_alignment i ∣ p)
    (SYMBOL : ∀ id ofs, i = Init_addrof id ofs →
      ∃ b, find_symbol ge id = some b) :
    ∃ m', store_init_data ge m b p i = some m' := by
  have DATA_STORE : ∀ chunk v,
      init_data_size i = size_chunk chunk →
      init_data_alignment i = align_chunk chunk →
      ∃ m', Mem.store chunk m b p v = some m' := by
    intro chunk v SIZE ALIGN
    have VALID : Mem.valid_access m chunk b p Writable := by
      constructor
      · rw [← SIZE]
        exact PERM
      · rw [← ALIGN]
        exact ALIGNED
    rcases Mem.valid_access_store m chunk b p v VALID with ⟨m', STORE⟩
    exact ⟨m', STORE⟩
  cases i with
  | Init_int8 n => exact DATA_STORE Mint8unsigned (Vint n) rfl rfl
  | Init_int16 n => exact DATA_STORE Mint16unsigned (Vint n) rfl rfl
  | Init_int32 n => exact DATA_STORE Mint32 (Vint n) rfl rfl
  | Init_int64 n => exact DATA_STORE Mint64 (Vlong n) rfl rfl
  | Init_float32 n => exact DATA_STORE Mfloat32 (Vsingle n) rfl rfl
  | Init_float64 n => exact DATA_STORE Mfloat64 (Vfloat n) rfl rfl
  | Init_space n => exact ⟨m, rfl⟩
  | Init_addrof id ofs =>
      rcases SYMBOL id ofs rfl with ⟨b', FIND⟩
      simp only [store_init_data, FIND]
      apply DATA_STORE Mptr (Vptr b' ofs)
      · exact init_data_size_addrof id ofs
      · simp [init_data_alignment, Mptr, align_chunk, Archi.ptr64]

@[rocq_alias Genv.store_init_data_list_exists]
theorem store_init_data_list_exists {F V : Type} (ge : t F V)
    (b : block) (il : List init_data) (m : mem) (p : _root_.Int)
    (PERM : Mem.range_perm m b p (p + init_data_list_size il)
      Cur Writable)
    (ALIGNED : init_data_list_aligned p il)
    (SYMBOLS : ∀ id ofs, Init_addrof id ofs ∈ il →
      ∃ b, find_symbol ge id = some b) :
    ∃ m', store_init_data_list ge m b p il = some m' := by
  induction il generalizing m p with
  | nil => exact ⟨m, rfl⟩
  | cons i il IH =>
      rcases ALIGNED with ⟨HEAD_ALIGNED, TAIL_ALIGNED⟩
      have HEAD_PERM : Mem.range_perm m b p
          (p + init_data_size i) Cur Writable := by
        intro ofs LOWER UPPER
        apply PERM ofs LOWER
        have TAIL_SIZE := init_data_list_size_pos il
        simp only [init_data_list_size] at PERM ⊢
        omega
      have HEAD_SYMBOLS : ∀ id ofs, i = Init_addrof id ofs →
          ∃ b, find_symbol ge id = some b := by
        intro id ofs EQUAL
        apply SYMBOLS id ofs
        subst i
        exact List.mem_cons_self
      rcases store_init_data_exists ge m b p i HEAD_PERM HEAD_ALIGNED
          HEAD_SYMBOLS with ⟨m1, HEAD_STORE⟩
      have TAIL_PERM : Mem.range_perm m1 b (p + init_data_size i)
          (p + init_data_size i + init_data_list_size il)
          Cur Writable := by
        intro ofs LOWER UPPER
        apply (store_init_data_perm ge Cur Writable b ofs i b m p m1
          HEAD_STORE).mp
        apply PERM ofs
        · have HEAD_SIZE := init_data_size_pos i
          omega
        · simpa only [init_data_list_size, add_assoc] using UPPER
      have TAIL_SYMBOLS : ∀ id ofs, Init_addrof id ofs ∈ il →
          ∃ b, find_symbol ge id = some b := by
        intro id ofs MEMBER
        exact SYMBOLS id ofs (List.mem_cons_of_mem i MEMBER)
      rcases IH m1 (p + init_data_size i) TAIL_PERM TAIL_ALIGNED
          TAIL_SYMBOLS with ⟨m2, TAIL_STORE⟩
      refine ⟨m2, ?_⟩
      simp only [store_init_data_list, HEAD_STORE]
      exact TAIL_STORE

@[rocq_alias Genv.alloc_global_exists]
theorem alloc_global_exists {F V : Type} (ge : t F V)
    (m : mem) (idg : ident × globdef F V)
    (VALID : match idg with
      | (_, Gfun _) => True
      | (_, Gvar v) =>
          init_data_list_aligned 0 v.gvar_init ∧
            ∀ i o, Init_addrof i o ∈ v.gvar_init →
              ∃ b, find_symbol ge i = some b) :
    ∃ m', alloc_global ge m idg = some m' := by
  rcases idg with ⟨id, gd⟩
  cases gd with
  | Gfun f =>
      rcases ALLOC : Mem.alloc m 0 1 with ⟨m1, b⟩
      have RANGE : Mem.range_perm m1 b 0 1 Cur Freeable := by
        intro ofs LOWER UPPER
        exact Mem.perm_alloc_2 m 0 1 m1 b ALLOC ofs Cur
          ⟨LOWER, UPPER⟩
      rcases Mem.range_perm_drop_2 m1 b 0 1 Nonempty RANGE with
        ⟨m2, DROP⟩
      refine ⟨m2, ?_⟩
      simp only [alloc_global, ALLOC, DROP]
  | Gvar v =>
      rcases VALID with ⟨ALIGNED, SYMBOLS⟩
      rcases ALLOC : Mem.alloc m 0 (init_data_list_size v.gvar_init) with
        ⟨m1, b⟩
      have RANGE1 : Mem.range_perm m1 b 0
          (init_data_list_size v.gvar_init) Cur Freeable := by
        intro ofs LOWER UPPER
        exact Mem.perm_alloc_2 m 0 (init_data_list_size v.gvar_init)
          m1 b ALLOC ofs Cur ⟨LOWER, UPPER⟩
      have WRITABLE1 : Mem.range_perm m1 b 0
          (0 + init_data_list_size v.gvar_init) Cur Writable := by
        intro ofs LOWER UPPER
        apply Mem.perm_implies m1 b ofs Cur Freeable Writable
        · apply RANGE1 ofs LOWER
          simpa only [zero_add] using UPPER
        · exact perm_F_any Writable
      rcases store_zeros_exists m1 b 0
          (init_data_list_size v.gvar_init) WRITABLE1 with ⟨m2, ZEROS⟩
      have RANGE2 : Mem.range_perm m2 b 0
          (init_data_list_size v.gvar_init) Cur Freeable := by
        intro ofs LOWER UPPER
        apply (store_zeros_perm Cur Freeable b ofs m1 b 0
          (init_data_list_size v.gvar_init) m2 ZEROS).mp
        exact RANGE1 ofs LOWER UPPER
      have WRITABLE2 : Mem.range_perm m2 b 0
          (0 + init_data_list_size v.gvar_init) Cur Writable := by
        intro ofs LOWER UPPER
        apply Mem.perm_implies m2 b ofs Cur Freeable Writable
        · apply RANGE2 ofs LOWER
          simpa only [zero_add] using UPPER
        · exact perm_F_any Writable
      rcases store_init_data_list_exists ge b v.gvar_init m2 0 WRITABLE2
          ALIGNED SYMBOLS with ⟨m3, STORE⟩
      have RANGE3 : Mem.range_perm m3 b 0
          (init_data_list_size v.gvar_init) Cur Freeable := by
        intro ofs LOWER UPPER
        apply (store_init_data_list_perm ge Cur Freeable b ofs
          v.gvar_init b m2 0 m3 STORE).mp
        exact RANGE2 ofs LOWER UPPER
      rcases Mem.range_perm_drop_2 m3 b 0
          (init_data_list_size v.gvar_init) (perm_globvar v) RANGE3 with
        ⟨m4, DROP⟩
      refine ⟨m4, ?_⟩
      simp only [alloc_global, ALLOC, ZEROS, STORE, DROP]

@[rocq_alias Genv.init_mem_exists]
theorem init_mem_exists {F V : Type} (p : program F V)
    (VALID : ∀ id v, (id, Gvar v) ∈ p.prog_defs →
      init_data_list_aligned 0 v.gvar_init ∧
        ∀ i o, Init_addrof i o ∈ v.gvar_init →
          ∃ b, find_symbol (globalenv p) i = some b) :
    ∃ m, init_mem p = some m := by
  have AUX : ∀ (defs : List (ident × globdef F V)) (m : mem),
      (∀ id v, (id, Gvar v) ∈ defs →
        init_data_list_aligned 0 v.gvar_init ∧
          ∀ i o, Init_addrof i o ∈ v.gvar_init →
            ∃ b, find_symbol (globalenv p) i = some b) →
      ∃ m', alloc_globals (globalenv p) m defs = some m' := by
    intro defs
    induction defs with
    | nil =>
        intro m _VALID
        exact ⟨m, rfl⟩
    | cons idg defs IH =>
        intro m VALID_DEFS
        rcases idg with ⟨id, gd⟩
        cases gd with
        | Gfun f =>
            rcases alloc_global_exists (globalenv p) m (id, Gfun f)
                True.intro with ⟨m1, HEAD⟩
            have TAIL_VALID : ∀ id' v, (id', Gvar v) ∈ defs →
                init_data_list_aligned 0 v.gvar_init ∧
                  ∀ i o, Init_addrof i o ∈ v.gvar_init →
                    ∃ b, find_symbol (globalenv p) i = some b := by
              intro id' v MEMBER
              exact VALID_DEFS id' v
                (List.mem_cons_of_mem (id, Gfun f) MEMBER)
            rcases IH m1 TAIL_VALID with ⟨m2, TAIL⟩
            refine ⟨m2, ?_⟩
            simp only [alloc_globals, HEAD]
            exact TAIL
        | Gvar v =>
            have HEAD_VALID := VALID_DEFS id v List.mem_cons_self
            rcases alloc_global_exists (globalenv p) m (id, Gvar v)
                HEAD_VALID with ⟨m1, HEAD⟩
            have TAIL_VALID : ∀ id' v', (id', Gvar v') ∈ defs →
                init_data_list_aligned 0 v'.gvar_init ∧
                  ∀ i o, Init_addrof i o ∈ v'.gvar_init →
                    ∃ b, find_symbol (globalenv p) i = some b := by
              intro id' v' MEMBER
              exact VALID_DEFS id' v'
                (List.mem_cons_of_mem (id, Gvar v) MEMBER)
            rcases IH m1 TAIL_VALID with ⟨m2, TAIL⟩
            refine ⟨m2, ?_⟩
            simp only [alloc_globals, HEAD]
            exact TAIL
  unfold init_mem
  exact AUX p.prog_defs Mem.empty VALID

@[rocq_alias Genv.readbytes_as_zero]
def readbytes_as_zero (m : mem) (b : block) (ofs len : _root_.Int) : Prop :=
  ∀ p n, ofs ≤ p → p + _root_.Int.ofNat n ≤ ofs + len →
    Mem.loadbytes m b p (_root_.Int.ofNat n) =
      some (List.replicate n (memval.Byte Byte.zero))

private theorem encode_val_zero_byte :
    encode_val Mint8unsigned Vzero = [memval.Byte Byte.zero] := by
  simp [encode_val, encode_int, rev_if_be, Archi.big_endian, inj_bytes,
    Vzero, Int.zero, Int.unsigned_repr_eq, Int.modulus, bytes_of_int,
    Byte.zero]

private theorem store_zero_content_same (m : mem) (b : block)
    (p : _root_.Int) (m' : mem)
    (STORE : Mem.store Mint8unsigned m b p Vzero = some m') :
    ZMap.get p (PMap.get b m'.mem_contents) = memval.Byte Byte.zero := by
  unfold Mem.store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m'
    unfold Mem.storeMem Mem.storeContents
    rw [PMap.gss, encode_val_zero_byte]
    simp [Mem.setN, ZMap.gss]
  · contradiction

private theorem store_zero_content_other (m : mem) (b : block)
    (p : _root_.Int) (m' : mem)
    (STORE : Mem.store Mint8unsigned m b p Vzero = some m')
    (q : _root_.Int) (DIF : q ≠ p) :
    ZMap.get q (PMap.get b m'.mem_contents) =
      ZMap.get q (PMap.get b m.mem_contents) := by
  unfold Mem.store at STORE
  split at STORE
  · simp only [Option.some.injEq] at STORE
    subst m'
    unfold Mem.storeMem Mem.storeContents
    rw [PMap.gss, encode_val_zero_byte]
    simp only [Mem.setN]
    rw [ZMap.gso q p (memval.Byte Byte.zero)
      (PMap.get b m.mem_contents) DIF]
  · contradiction

private theorem store_zeros_nat_contents (m : mem) (b : block)
    (p : _root_.Int) (n : Nat) (m' : mem)
    (STORE : store_zeros_nat m b p n = some m') :
    (∀ q, p ≤ q → q < p + _root_.Int.ofNat n →
      ZMap.get q (PMap.get b m'.mem_contents) = memval.Byte Byte.zero) ∧
    ∀ q, (q < p ∨ p + _root_.Int.ofNat n ≤ q) →
      ZMap.get q (PMap.get b m'.mem_contents) =
        ZMap.get q (PMap.get b m.mem_contents) := by
  induction n generalizing m p m' with
  | zero =>
      simp only [store_zeros_nat, Option.some.injEq] at STORE
      subst m'
      constructor
      · intro q Hlo Hhi
        simp only [Int.ofNat_eq_natCast, Nat.cast_zero, add_zero] at Hhi
        omega
      · intros
        rfl
  | succ n ih =>
      simp only [store_zeros_nat] at STORE
      cases Hstore : Mem.store Mint8unsigned m b p Vzero with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          have IH := ih m1 (p + 1) m' STORE
          have Hbound : p + _root_.Int.ofNat (n + 1) =
              (p + 1) + _root_.Int.ofNat n := by
            simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
            omega
          constructor
          · intro q Hlo Hhi
            by_cases HEQ : q = p
            · subst q
              exact (IH.2 p (Or.inl (by omega))).trans
                (store_zero_content_same m b p m1 Hstore)
            · apply IH.1 q
              · omega
              · rw [← Hbound]
                exact Hhi
          · intro q Hout
            have Hout' : q < p + 1 ∨
                (p + 1) + _root_.Int.ofNat n ≤ q := by
              rw [← Hbound]
              rcases Hout with Hout | Hout
              · exact Or.inl (by omega)
              · exact Or.inr Hout
            have Hrec := IH.2 q Hout'
            have Hne : q ≠ p := by
              rcases Hout with Hout | Hout
              · omega
              · rw [Hbound] at Hout
                have Hn0 : 0 ≤ _root_.Int.ofNat n := by
                  rw [Int.ofNat_eq_natCast]
                  exact Int.natCast_nonneg n
                omega
            exact Hrec.trans (store_zero_content_other m b p m1 Hstore q Hne)

private theorem store_zeros_nat_range_perm (m : mem) (b : block)
    (p : _root_.Int) (n : Nat) (m' : mem)
    (STORE : store_zeros_nat m b p n = some m') :
    Mem.range_perm m' b p (p + _root_.Int.ofNat n) Cur Writable := by
  induction n generalizing m p m' with
  | zero =>
      intro ofs Hlo Hhi
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, add_zero] at Hhi
      omega
  | succ n ih =>
      simp only [store_zeros_nat] at STORE
      cases Hstore : Mem.store Mint8unsigned m b p Vzero with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore, Option.bind_some] at STORE
          have Htail := ih m1 (p + 1) m' STORE
          have Hvalid : Mem.valid_access m Mint8unsigned b p Writable := by
            unfold Mem.store at Hstore
            split at Hstore
            · assumption
            · contradiction
          intro ofs Hlo Hhi
          by_cases HEQ : ofs = p
          · subst ofs
            apply (store_zeros_nat_perm m1 b (p + 1) n m' STORE
              Cur Writable b p).mp
            exact Mem.perm_store_1 Mint8unsigned m b p Vzero m1 Hstore
              b p Cur Writable (Hvalid.1 p (by omega) (by
                simp [size_chunk]))
          · apply Htail ofs
            · omega
            · simp only [Int.ofNat_eq_natCast, Nat.cast_succ] at Hhi ⊢
              omega

private theorem getN_eq_replicate (n : Nat) (p : _root_.Int)
    (c : ZMap.t memval) (x : memval)
    (H : ∀ idx, idx < n →
      ZMap.get (p + _root_.Int.ofNat idx) c = x) :
    Mem.getN n p c = List.replicate n x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      simp only [Mem.getN, List.replicate_succ]
      have H0 : ZMap.get p c = x := by
        simpa [Int.ofNat_eq_natCast] using H 0 (by omega)
      rw [H0]
      congr 1
      apply ih
      intro idx Hidx
      have HH := H (idx + 1) (by omega)
      simpa only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one,
        add_assoc, add_comm, add_left_comm] using HH

@[rocq_alias Genv.store_zeros_loadbytes]
theorem store_zeros_loadbytes (m : mem) (b : block) (p n : _root_.Int)
    (m' : mem) (STORE : store_zeros m b p n = some m') :
    readbytes_as_zero m' b p n := by
  intro p0 n0 Hlo Hhi
  have Hn0nonneg : 0 ≤ _root_.Int.ofNat n0 := by
    rw [Int.ofNat_eq_natCast]
    exact Int.natCast_nonneg n0
  have Hn : 0 ≤ n := by omega
  have HnEq : _root_.Int.ofNat n.toNat = n := Int.toNat_of_nonneg Hn
  have HPERM := store_zeros_nat_range_perm m b p n.toNat m' STORE
  have HREAD : Mem.range_perm m' b p0
      (p0 + _root_.Int.ofNat n0) Cur Readable := by
    intro ofs Hofs0 Hofs1
    apply Mem.perm_implies m' b ofs Cur Writable Readable
    · apply HPERM ofs
      · omega
      · rw [HnEq]
        omega
    · exact perm_W_R
  unfold Mem.loadbytes
  rw [if_pos HREAD]
  congr 1
  apply getN_eq_replicate
  intro idx Hidx
  have Hidx0 : 0 ≤ _root_.Int.ofNat idx := by
    rw [Int.ofNat_eq_natCast]
    exact Int.natCast_nonneg idx
  have Hidxlt : _root_.Int.ofNat idx < _root_.Int.ofNat n0 := by
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    exact Int.ofNat_lt.mpr Hidx
  exact (store_zeros_nat_contents m b p n.toNat m' STORE).1
    (p0 + _root_.Int.ofNat idx) (by omega) (by
      rw [HnEq]
      omega)

@[rocq_alias Genv.bytes_of_init_data]
def bytes_of_init_data {F V : Type} (ge : t F V) : init_data → List memval
  | Init_int8 n => inj_bytes (encode_int 1 (Int.unsigned n))
  | Init_int16 n => inj_bytes (encode_int 2 (Int.unsigned n))
  | Init_int32 n => inj_bytes (encode_int 4 (Int.unsigned n))
  | Init_int64 n => inj_bytes (encode_int 8 (Int64.unsigned n))
  | Init_float32 n =>
      inj_bytes (encode_int 4 (Int.unsigned (Float32.to_bits n)))
  | Init_float64 n =>
      inj_bytes (encode_int 8 (Int64.unsigned (Float.to_bits n)))
  | Init_space n => List.replicate n.toNat (memval.Byte Byte.zero)
  | Init_addrof id ofs =>
      match find_symbol ge id with
      | some b => inj_value (if Archi.ptr64 then Q64 else Q32) (Vptr b ofs)
      | none => List.replicate (if Archi.ptr64 then 8 else 4) memval.Undef

@[rocq_alias Genv.store_init_data_loadbytes]
theorem store_init_data_loadbytes {F V : Type} (ge : t F V)
    (m : mem) (b : block) (p : _root_.Int) (i : init_data) (m' : mem)
    (STORE : store_init_data ge m b p i = some m')
    (ZERO : readbytes_as_zero m b p (init_data_size i)) :
    Mem.loadbytes m' b p (init_data_size i) = some (bytes_of_init_data ge i) := by
  cases i with
  | Init_int8 n =>
      simpa [bytes_of_init_data, encode_val] using!
        Mem.loadbytes_store_same Mint8unsigned m b p (Vint n) m' STORE
  | Init_int16 n =>
      simpa [bytes_of_init_data, encode_val] using!
        Mem.loadbytes_store_same Mint16unsigned m b p (Vint n) m' STORE
  | Init_int32 n =>
      simpa [bytes_of_init_data, encode_val] using!
        Mem.loadbytes_store_same Mint32 m b p (Vint n) m' STORE
  | Init_int64 n =>
      simpa [bytes_of_init_data, encode_val] using!
        Mem.loadbytes_store_same Mint64 m b p (Vlong n) m' STORE
  | Init_float32 n =>
      simpa [bytes_of_init_data, encode_val] using!
        Mem.loadbytes_store_same Mfloat32 m b p (Vsingle n) m' STORE
  | Init_float64 n =>
      simpa [bytes_of_init_data, encode_val] using!
        Mem.loadbytes_store_same Mfloat64 m b p (Vfloat n) m' STORE
  | Init_space n =>
      simp only [store_init_data, Option.some.injEq] at STORE
      subst m'
      have HEQ : _root_.Int.ofNat n.toNat = max n 0 := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_toNat]
      change readbytes_as_zero m b p (max n 0) at ZERO
      change Mem.loadbytes m b p (max n 0) =
        some (List.replicate n.toNat (memval.Byte Byte.zero))
      rw [← HEQ]
      exact ZERO p n.toNat (by omega) (by omega)
  | Init_addrof id ofs =>
      simp only [store_init_data] at STORE
      cases Hsym : find_symbol ge id with
      | none => simp [Hsym] at STORE
      | some b' =>
          rw [Hsym] at STORE
          rw [init_data_size_addrof]
          simpa [bytes_of_init_data, Hsym, encode_val, Mptr, Archi.ptr64] using
            Mem.loadbytes_store_same Mptr m b p (Vptr b' ofs) m' STORE

@[rocq_alias Genv.bytes_of_init_data_list]
def bytes_of_init_data_list {F V : Type} (ge : t F V) :
    List init_data → List memval
  | [] => []
  | i :: il => bytes_of_init_data ge i ++ bytes_of_init_data_list ge il

@[rocq_alias Genv.store_init_data_list_loadbytes]
theorem store_init_data_list_loadbytes {F V : Type} (ge : t F V)
    (b : block) (il : List init_data) (m : mem) (p : _root_.Int) (m' : mem)
    (STORE : store_init_data_list ge m b p il = some m')
    (ZERO : readbytes_as_zero m b p (init_data_list_size il)) :
    Mem.loadbytes m' b p (init_data_list_size il) =
      some (bytes_of_init_data_list ge il) := by
  induction il generalizing m p m' with
  | nil =>
      simp only [init_data_list_size, bytes_of_init_data_list]
      exact Mem.loadbytes_empty m' b p 0 (by omega)
  | cons i il IH =>
      simp only [store_init_data_list] at STORE
      cases Hstore : store_init_data ge m b p i with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore] at STORE
          have IPOS := init_data_size_pos i
          have LPOS := init_data_list_size_pos il
          have ZEROHEAD : readbytes_as_zero m b p (init_data_size i) := by
            intro q n Hlo Hhi
            apply ZERO q n Hlo
            simp only [init_data_list_size]
            omega
          have HEAD1 : Mem.loadbytes m1 b p (init_data_size i) =
              some (bytes_of_init_data ge i) :=
            store_init_data_loadbytes ge m b p i m1 Hstore ZEROHEAD
          let PHEAD : block → _root_.Int → Prop :=
            fun b' q => b' = b ∧ q < p + init_data_size i
          have UTAIL : Mem.unchanged_on PHEAD m1 m' := by
            apply store_init_data_list_unchanged ge PHEAD b il m1
              (p + init_data_size i) m' STORE
            intro q Hlo HQ
            exact (not_lt_of_ge Hlo HQ.2)
          have HEAD : Mem.loadbytes m' b p (init_data_size i) =
              some (bytes_of_init_data ge i) := by
            apply Mem.loadbytes_unchanged_on PHEAD m1 m' b p
              (init_data_size i) (bytes_of_init_data ge i) UTAIL
            · intro q Hlo Hhi
              exact ⟨rfl, Hhi⟩
            · exact HEAD1
          let PTAIL : block → _root_.Int → Prop :=
            fun b' q => b' = b ∧ p + init_data_size i ≤ q
          have UHEAD : Mem.unchanged_on PTAIL m m1 := by
            apply store_init_data_unchanged ge PTAIL b i m p m1 Hstore
            intro q Hlo Hhi HQ
            exact (not_le_of_gt Hhi HQ.2)
          have ZEROTAIL : readbytes_as_zero m1 b
              (p + init_data_size i) (init_data_list_size il) := by
            intro q n Hlo Hhi
            have OLD : Mem.loadbytes m b q (_root_.Int.ofNat n) =
                some (List.replicate n (memval.Byte Byte.zero)) := by
              apply ZERO q n
              · omega
              · simp only [init_data_list_size]
                omega
            apply Mem.loadbytes_unchanged_on PTAIL m m1 b q
              (_root_.Int.ofNat n)
              (List.replicate n (memval.Byte Byte.zero)) UHEAD
            · intro q' Hqlo Hqhi
              exact ⟨rfl, le_trans Hlo Hqlo⟩
            · exact OLD
          have TAIL : Mem.loadbytes m' b (p + init_data_size i)
              (init_data_list_size il) =
              some (bytes_of_init_data_list ge il) :=
            IH m1 (p + init_data_size i) m' STORE ZEROTAIL
          exact Mem.loadbytes_concat m' b p (init_data_size i)
            (init_data_list_size il) (bytes_of_init_data ge i)
            (bytes_of_init_data_list ge il) HEAD TAIL IPOS LPOS

@[rocq_alias Genv.read_as_zero]
def read_as_zero (m : mem) (b : block) (ofs len : _root_.Int) : Prop :=
  ∀ chunk p, ofs ≤ p → p + size_chunk chunk ≤ ofs + len →
    align_chunk chunk ∣ p →
      Mem.load chunk m b p = some
        (match chunk with
        | Mint8unsigned | Mint8signed | Mint16unsigned | Mint16signed |
            Mint32 | Many32 => Vint Int.zero
        | Mint64 | Many64 => Vlong Int64.zero
        | Mfloat32 => Vsingle Float32.zero
        | Mfloat64 => Vfloat Float.zero)

@[rocq_alias Genv.read_as_zero_unchanged]
theorem read_as_zero_unchanged (P : block → _root_.Int → Prop)
    (m m' : mem) (b : block) (ofs len : _root_.Int)
    (CONC : m.mem_concrete = m'.mem_concrete)
    (ZERO : read_as_zero m b ofs len)
    (UNCHANGED : Mem.unchanged_on P m m')
    (PRED : ∀ i, ofs ≤ i → i < ofs + len → P b i) :
    read_as_zero m' b ofs len := by
  intro chunk p Hlo Hhi HALIGN
  have OLD := ZERO chunk p Hlo Hhi HALIGN
  have HVALID : Mem.valid_access m chunk b p Readable := by
    unfold Mem.load at OLD
    split at OLD
    next H => exact H
    next H => contradiction
  have HPERM : Mem.perm m b p Cur Readable := by
    apply HVALID.1 p
    · omega
    · have HPOS := size_chunk_pos chunk
      omega
  have VLD := Mem.perm_valid_block m b p Cur Readable HPERM
  have SAME := Mem.load_unchanged_on_2 P m m' chunk b p CONC
    UNCHANGED VLD (by
      intro i Hilo Hihi
      apply PRED i
      · omega
      · omega)
  exact SAME.trans OLD

private theorem int_of_bytes_replicate_zero (n : Nat) :
    int_of_bytes (List.replicate n Byte.zero) = 0 := by
  induction n with
  | zero => rfl
  | succ n IH =>
      simp only [List.replicate_succ, int_of_bytes, Byte.unsigned_zero,
        IH, zero_mul, add_zero]

private theorem decode_int_replicate_zero (n : Nat) :
    decode_int (List.replicate n Byte.zero) = 0 := by
  unfold decode_int rev_if_be
  simp only [Archi.big_endian, Bool.false_eq_true, if_false,
    List.reverse_replicate]
  exact int_of_bytes_replicate_zero n

private theorem proj_bytes_replicate_zero (n : Nat) :
    proj_bytes (List.replicate n (memval.Byte Byte.zero)) =
      some (List.replicate n Byte.zero) := by
  induction n with
  | zero => rfl
  | succ n IH =>
      simp only [List.replicate_succ, proj_bytes, IH, Option.map]

private theorem normalize_replicate_zero (chunk : memory_chunk)
    (m : mem) :
    Mem.normalize_mvs chunk m
        (List.replicate (size_chunk_nat chunk) (memval.Byte Byte.zero)) =
      List.replicate (size_chunk_nat chunk) (memval.Byte Byte.zero) := by
  have HMAP : List.map (Mem.decodeNormalizeMv m)
        (List.replicate (size_chunk_nat chunk) (memval.Byte Byte.zero)) =
      List.replicate (size_chunk_nat chunk) (memval.Byte Byte.zero) := by
    induction size_chunk_nat chunk with
    | zero => rfl
    | succ n IH =>
        simp only [List.replicate_succ, List.map_cons,
          Mem.decodeNormalizeMv, List.cons.injEq, true_and]
        exact IH
  unfold Mem.normalize_mvs
  split
  next H => exact HMAP
  next H => rfl

private theorem int_sign_ext_8_zero : Int.sign_ext 8 Int.zero = Int.zero := by
  apply word_ext
  unfold Int.sign_ext wordSignExt
  have HZ : Int.zero.intval = 0 := Int.unsigned_zero
  rw [HZ]
  decide

private theorem int_sign_ext_16_zero : Int.sign_ext 16 Int.zero = Int.zero := by
  apply word_ext
  unfold Int.sign_ext wordSignExt
  have HZ : Int.zero.intval = 0 := Int.unsigned_zero
  rw [HZ]
  decide

private theorem int_zero_ext_8_zero : Int.zero_ext 8 Int.zero = Int.zero := by
  apply word_ext
  unfold Int.zero_ext wordZeroExt
  have HZ : Int.zero.intval = 0 := Int.unsigned_zero
  rw [HZ]
  decide

private theorem int_zero_ext_16_zero : Int.zero_ext 16 Int.zero = Int.zero := by
  apply word_ext
  unfold Int.zero_ext wordZeroExt
  have HZ : Int.zero.intval = 0 := Int.unsigned_zero
  rw [HZ]
  decide

private theorem float32_of_bits_zero :
    Float32.of_bits (Int.repr 0) = Float32.zero := by
  unfold Float32.of_bits Float32.zero
  rw [Int.unsigned_repr_eq]
  change BitVec.ofInt 32 (0 % Int.modulus) = BitVec.ofNat 32 0
  have HM : Int.modulus = (4294967296 : _root_.Int) := by rfl
  rw [HM]
  decide

private theorem float_of_bits_zero :
    Float.of_bits (Int64.repr 0) = Float.zero := by
  unfold Float.of_bits Float.zero
  rw [Int64.unsigned_repr_eq]
  change BitVec.ofInt 64 (0 % Int64.modulus) = BitVec.ofNat 64 0
  have HM : Int64.modulus = (18446744073709551616 : _root_.Int) := by rfl
  rw [HM]
  decide

private theorem decode_val_replicate_zero (chunk : memory_chunk) :
    decode_val chunk
        (List.replicate (size_chunk_nat chunk) (memval.Byte Byte.zero)) =
      match chunk with
      | Mint8unsigned | Mint8signed | Mint16unsigned | Mint16signed |
          Mint32 | Many32 => Vint Int.zero
      | Mint64 | Many64 => Vlong Int64.zero
      | Mfloat32 => Vsingle Float32.zero
      | Mfloat64 => Vfloat Float.zero := by
  cases chunk with
  | Mint8signed =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      exact int_sign_ext_8_zero
  | Mint8unsigned =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      exact int_zero_ext_8_zero
  | Mint16signed =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      exact int_sign_ext_16_zero
  | Mint16unsigned =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      exact int_zero_ext_16_zero
  | Mint32 =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      rfl
  | Mint64 =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      rfl
  | Mfloat32 =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      exact float32_of_bits_zero
  | Mfloat64 =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      exact float_of_bits_zero
  | Many32 =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      rfl
  | Many64 =>
      unfold decode_val
      rw [proj_bytes_replicate_zero]
      simp only
      congr 1
      rw [decode_int_replicate_zero]
      rfl

@[rocq_alias Genv.store_zeros_read_as_zero]
theorem store_zeros_read_as_zero (m : mem) (b : block)
    (p n : _root_.Int) (m' : mem)
    (STORE : store_zeros m b p n = some m') : read_as_zero m' b p n := by
  intro chunk q Hlo Hhi HALIGN
  have ZERO := store_zeros_loadbytes m b p n m' STORE
  have LOADBYTES : Mem.loadbytes m' b q (size_chunk chunk) =
      some (List.replicate (size_chunk_nat chunk) (memval.Byte Byte.zero)) := by
    have HZERO := ZERO q (size_chunk_nat chunk) Hlo
    rw [← size_chunk_conv chunk] at HZERO
    exact HZERO Hhi
  have LOAD := Mem.loadbytes_load chunk m' b q
    (List.replicate (size_chunk_nat chunk) (memval.Byte Byte.zero))
    LOADBYTES HALIGN
  rw [LOAD]
  rw [normalize_replicate_zero chunk m']
  exact congrArg some (decode_val_replicate_zero chunk)

@[rocq_alias Genv.load_store_init_data]
def load_store_init_data {F V : Type} (ge : t F V) (m : mem)
    (b : block) (p : _root_.Int) : List init_data → Prop
  | [] => True
  | Init_int8 n :: il =>
      Mem.load Mint8unsigned m b p = some (Vint (Int.zero_ext 8 n)) ∧
        load_store_init_data ge m b (p + 1) il
  | Init_int16 n :: il =>
      Mem.load Mint16unsigned m b p = some (Vint (Int.zero_ext 16 n)) ∧
        load_store_init_data ge m b (p + 2) il
  | Init_int32 n :: il =>
      Mem.load Mint32 m b p = some (Vint n) ∧
        load_store_init_data ge m b (p + 4) il
  | Init_int64 n :: il =>
      Mem.load Mint64 m b p = some (Vlong n) ∧
        load_store_init_data ge m b (p + 8) il
  | Init_float32 n :: il =>
      Mem.load Mfloat32 m b p = some (Vsingle n) ∧
        load_store_init_data ge m b (p + 4) il
  | Init_float64 n :: il =>
      Mem.load Mfloat64 m b p = some (Vfloat n) ∧
        load_store_init_data ge m b (p + 8) il
  | Init_addrof symb ofs :: il =>
      (∃ b', find_symbol ge symb = some b' ∧
        Mem.load Mptr m b p = some (Vptr b' ofs)) ∧
        load_store_init_data ge m b (p + size_chunk Mptr) il
  | Init_space n :: il =>
      read_as_zero m b p n ∧
        load_store_init_data ge m b (p + max n 0) il

@[rocq_alias Genv.concrete_store_init_data]
theorem concrete_store_init_data {F V : Type} (ge : t F V)
    (m1 : mem) (b : block) (p : _root_.Int) (id : init_data) (m2 : mem)
    (STORE : store_init_data ge m1 b p id = some m2) :
    m1.mem_concrete = m2.mem_concrete := by
  cases id with
  | Init_int8 n =>
      exact Mem.concrete_store Mint8unsigned m1 m2 b p (Vint n) STORE
  | Init_int16 n =>
      exact Mem.concrete_store Mint16unsigned m1 m2 b p (Vint n) STORE
  | Init_int32 n =>
      exact Mem.concrete_store Mint32 m1 m2 b p (Vint n) STORE
  | Init_int64 n =>
      exact Mem.concrete_store Mint64 m1 m2 b p (Vlong n) STORE
  | Init_float32 n =>
      exact Mem.concrete_store Mfloat32 m1 m2 b p (Vsingle n) STORE
  | Init_float64 n =>
      exact Mem.concrete_store Mfloat64 m1 m2 b p (Vfloat n) STORE
  | Init_space n =>
      simp only [store_init_data, Option.some.injEq] at STORE
      subst m2
      rfl
  | Init_addrof symb ofs =>
      simp only [store_init_data] at STORE
      cases Hsym : find_symbol ge symb with
      | none => simp [Hsym] at STORE
      | some b' =>
          rw [Hsym] at STORE
          exact Mem.concrete_store Mptr m1 m2 b p (Vptr b' ofs) STORE

@[rocq_alias Genv.concrete_store_init_data_list]
theorem concrete_store_init_data_list {F V : Type} (ge : t F V)
    (m1 : mem) (b : block) (p : _root_.Int) (idl : List init_data) (m2 : mem)
    (STORE : store_init_data_list ge m1 b p idl = some m2) :
    m1.mem_concrete = m2.mem_concrete := by
  induction idl generalizing m1 p m2 with
  | nil =>
      simp only [store_init_data_list, Option.some.injEq] at STORE
      subst m2
      rfl
  | cons id idl IH =>
      simp only [store_init_data_list] at STORE
      cases Hstore : store_init_data ge m1 b p id with
      | none => simp [Hstore] at STORE
      | some m3 =>
          simp only [Hstore] at STORE
          exact (concrete_store_init_data ge m1 b p id m3 Hstore).trans
            (IH m3 (p + init_data_size id) m2 STORE)

@[rocq_alias Genv.store_init_data_same_conc]
theorem store_init_data_same_conc {F V : Type} (ge : t F V)
    (m : mem) (b : block) (p : _root_.Int) (id : init_data) (m' : mem)
    (STORE : store_init_data ge m b p id = some m') :
    m.mem_concrete = m'.mem_concrete := by
  exact concrete_store_init_data ge m b p id m' STORE

@[rocq_alias Genv.store_init_data_list_same_conc]
theorem store_init_data_list_same_conc {F V : Type} (ge : t F V)
    (m : mem) (b : block) (p : _root_.Int) (il : List init_data) (m' : mem)
    (STORE : store_init_data_list ge m b p il = some m') :
    m.mem_concrete = m'.mem_concrete := by
  exact concrete_store_init_data_list ge m b p il m' STORE

@[rocq_alias Genv.store_init_data_list_charact]
theorem store_init_data_list_charact {F V : Type} (ge : t F V)
    (b : block) (il : List init_data) (m : mem) (p : _root_.Int)
    (m' : mem) (STORE : store_init_data_list ge m b p il = some m')
    (ZERO : read_as_zero m b p (init_data_list_size il)) :
    load_store_init_data ge m' b p il := by
  have A : ∀ (chunk : memory_chunk) (v : val) (m0 : mem)
      (p0 : _root_.Int) (m1 : mem) (il0 : List init_data) (m2 : mem),
      Mem.store chunk m0 b p0 v = some m1 →
      store_init_data_list ge m1 b (p0 + size_chunk chunk) il0 = some m2 →
      Mem.load chunk m2 b p0 = some (Val.load_result chunk v) := by
    intro chunk v m0 p0 m1 il0 m2 HSTORE HSTORELIST
    let P : block → _root_.Int → Prop :=
      fun _ ofs => ofs < p0 + size_chunk chunk
    have CONC := store_init_data_list_same_conc ge m1 b
      (p0 + size_chunk chunk) il0 m2 HSTORELIST
    have UNCHANGED : Mem.unchanged_on P m1 m2 := by
      apply store_init_data_list_unchanged ge P b il0 m1
        (p0 + size_chunk chunk) m2 HSTORELIST
      intro ofs Hlo
      exact not_lt_of_ge Hlo
    have LOAD := Mem.load_store_same chunk m0 b p0 v m1 HSTORE
    apply Mem.load_unchanged_on_concrete P m1 m2 chunk b p0
      (Val.load_result chunk v) CONC UNCHANGED
    · intro ofs Hlo Hhi
      exact Hhi
    · exact LOAD
  induction il generalizing m p m' with
  | nil => trivial
  | cons a il IH =>
      simp only [store_init_data_list] at STORE
      cases Hstore : store_init_data ge m b p a with
      | none => simp [Hstore] at STORE
      | some m1 =>
          simp only [Hstore] at STORE
          let PTAIL : block → _root_.Int → Prop :=
            fun _ ofs => p + init_data_size a ≤ ofs
          have CONCHEAD := store_init_data_same_conc ge m b p a m1 Hstore
          have UHEAD : Mem.unchanged_on PTAIL m m1 := by
            apply store_init_data_unchanged ge PTAIL b a m p m1 Hstore
            intro ofs Hlo Hhi HP
            exact (not_le_of_gt Hhi) HP
          have ZEROTAIL0 : read_as_zero m b (p + init_data_size a)
              (init_data_list_size il) := by
            intro chunk q Hlo Hhi HALIGN
            apply ZERO chunk q
            · have APOS := init_data_size_pos a
              omega
            · simp only [init_data_list_size]
              omega
            · exact HALIGN
          have ZEROTAIL : read_as_zero m1 b (p + init_data_size a)
              (init_data_list_size il) := by
            apply read_as_zero_unchanged PTAIL m m1 b
              (p + init_data_size a) (init_data_list_size il)
              CONCHEAD ZEROTAIL0 UHEAD
            intro q Hlo Hhi
            exact Hlo
          have D := IH m1 (p + init_data_size a) m' STORE ZEROTAIL
          cases a with
          | Init_int8 n =>
              simp only [store_init_data] at Hstore
              constructor
              · simpa [Val.load_result] using
                  A Mint8unsigned (Vint n) m p m1 il m' Hstore STORE
              · exact D
          | Init_int16 n =>
              simp only [store_init_data] at Hstore
              constructor
              · simpa [Val.load_result] using
                  A Mint16unsigned (Vint n) m p m1 il m' Hstore STORE
              · exact D
          | Init_int32 n =>
              simp only [store_init_data] at Hstore
              constructor
              · simpa [Val.load_result] using
                  A Mint32 (Vint n) m p m1 il m' Hstore STORE
              · exact D
          | Init_int64 n =>
              simp only [store_init_data] at Hstore
              constructor
              · simpa [Val.load_result] using
                  A Mint64 (Vlong n) m p m1 il m' Hstore STORE
              · exact D
          | Init_float32 f =>
              simp only [store_init_data] at Hstore
              constructor
              · simpa [Val.load_result] using
                  A Mfloat32 (Vsingle f) m p m1 il m' Hstore STORE
              · exact D
          | Init_float64 f =>
              simp only [store_init_data] at Hstore
              constructor
              · simpa [Val.load_result] using
                  A Mfloat64 (Vfloat f) m p m1 il m' Hstore STORE
              · exact D
          | Init_space n =>
              simp only [store_init_data, Option.some.injEq] at Hstore
              subst m1
              constructor
              · let PHEAD : block → _root_.Int → Prop :=
                  fun _ ofs => ofs < p + init_data_size (Init_space n)
                have CONCTAIL := store_init_data_list_same_conc ge m b
                  (p + init_data_size (Init_space n)) il m' STORE
                have UTAIL : Mem.unchanged_on PHEAD m m' := by
                  apply store_init_data_list_unchanged ge PHEAD b il m
                    (p + init_data_size (Init_space n)) m' STORE
                  intro ofs Hlo
                  exact not_lt_of_ge Hlo
                have ZEROHEAD : read_as_zero m b p n := by
                  intro chunk q Hlo Hhi HALIGN
                  apply ZERO chunk q Hlo
                  · simp only [init_data_list_size, init_data_size]
                    have LPOS := init_data_list_size_pos il
                    omega
                  · exact HALIGN
                apply read_as_zero_unchanged PHEAD m m' b p n
                  CONCTAIL ZEROHEAD UTAIL
                intro q Hlo Hhi
                simp only [PHEAD, init_data_size]
                omega
              · exact D
          | Init_addrof symb ofs =>
              simp only [store_init_data] at Hstore
              cases Hsym : find_symbol ge symb with
              | none => simp [Hsym] at Hstore
              | some b' =>
                  rw [Hsym] at Hstore
                  rw [init_data_size_addrof] at STORE D
                  constructor
                  · refine ⟨b', Hsym, ?_⟩
                    simpa [Val.load_result, Mptr, Archi.ptr64] using
                      A Mptr (Vptr b' ofs) m p m1 il m' Hstore STORE
                  · exact D

private theorem store_zeros_nat_concrete (m1 : mem) (b : block)
    (p : _root_.Int) (n : Nat) (m2 : mem)
    (STORE : store_zeros_nat m1 b p n = some m2) :
    m1.mem_concrete = m2.mem_concrete := by
  induction n generalizing m1 p m2 with
  | zero =>
      simp only [store_zeros_nat, Option.some.injEq] at STORE
      subst m2
      rfl
  | succ n IH =>
      simp only [store_zeros_nat] at STORE
      cases Hstore : Mem.store Mint8unsigned m1 b p Vzero with
      | none => simp [Hstore] at STORE
      | some m3 =>
          simp only [Hstore, Option.bind_some] at STORE
          exact (Mem.concrete_store Mint8unsigned m1 m3 b p Vzero Hstore).trans
            (IH m3 (p + 1) m2 STORE)

@[rocq_alias Genv.concrete_store_zeros]
theorem concrete_store_zeros (m1 : mem) (b : block) (p n : _root_.Int)
    (m2 : mem) (STORE : store_zeros m1 b p n = some m2) :
    m1.mem_concrete = m2.mem_concrete := by
  exact store_zeros_nat_concrete m1 b p n.toNat m2 STORE

@[rocq_alias Genv.store_zeros_same_conc]
theorem store_zeros_same_conc (m : mem) (b : block) (p n : _root_.Int)
    (m' : mem) (STORE : store_zeros m b p n = some m') :
    m.mem_concrete = m'.mem_concrete := by
  exact concrete_store_zeros m b p n m' STORE

@[rocq_alias Genv.alloc_global_concrete]
theorem alloc_global_concrete {F V : Type} (ge : t F V)
    (m1 : mem) (idg : ident × globdef F V) (m2 : mem)
    (ALLOC : alloc_global ge m1 idg = some m2) :
    m2.mem_concrete = m1.mem_concrete := by
  rcases idg with ⟨id, gd⟩
  cases gd with
  | Gfun f =>
      rcases Halloc : Mem.alloc m1 0 1 with ⟨m3, b⟩
      simp only [alloc_global, Halloc] at ALLOC
      exact (Mem.concrete_drop m3 b 0 1 Nonempty m2 ALLOC).symm.trans
        (Mem.concrete_alloc m1 0 1 m3 b Halloc).symm
  | Gvar v =>
      rcases Halloc : Mem.alloc m1 0 (init_data_list_size v.gvar_init) with
        ⟨m3, b⟩
      cases Hzeros : store_zeros m3 b 0
          (init_data_list_size v.gvar_init) with
      | none => simp [alloc_global, Halloc, Hzeros] at ALLOC
      | some m4 =>
          cases Hinit : store_init_data_list ge m4 b 0 v.gvar_init with
          | none => simp [alloc_global, Halloc, Hzeros, Hinit] at ALLOC
          | some m5 =>
              simp only [alloc_global, Halloc, Hzeros, Hinit] at ALLOC
              exact (Mem.concrete_drop m5 b 0
                (init_data_list_size v.gvar_init) (perm_globvar v) m2 ALLOC).symm.trans
                ((concrete_store_init_data_list ge m4 b 0 v.gvar_init m5 Hinit).symm.trans
                  ((concrete_store_zeros m3 b 0
                    (init_data_list_size v.gvar_init) m4 Hzeros).symm.trans
                    (Mem.concrete_alloc m1 0
                      (init_data_list_size v.gvar_init) m3 b Halloc).symm))

@[rocq_alias Genv.alloc_global_same_conc]
theorem alloc_global_same_conc {F V : Type} (ge : t F V)
    (m m' : mem) (gl : ident × globdef F V)
    (ALLOC : alloc_global ge m gl = some m') :
    m.mem_concrete = m'.mem_concrete := by
  exact (alloc_global_concrete ge m gl m' ALLOC).symm

@[rocq_alias Genv.load_store_init_data_invariant]
theorem load_store_init_data_invariant {F V : Type} (ge : t F V)
    (m m' : mem) (b : block)
    (LOAD : ∀ chunk ofs, Mem.load chunk m' b ofs = Mem.load chunk m b ofs)
    (il : List init_data) (p : _root_.Int)
    (INIT : load_store_init_data ge m b p il) :
    load_store_init_data ge m' b p il := by
  induction il generalizing p with
  | nil => trivial
  | cons id il IH =>
      cases id with
      | Init_int8 n =>
          constructor
          · rw [LOAD]
            exact INIT.1
          · exact IH (p + 1) INIT.2
      | Init_int16 n =>
          constructor
          · rw [LOAD]
            exact INIT.1
          · exact IH (p + 2) INIT.2
      | Init_int32 n =>
          constructor
          · rw [LOAD]
            exact INIT.1
          · exact IH (p + 4) INIT.2
      | Init_int64 n =>
          constructor
          · rw [LOAD]
            exact INIT.1
          · exact IH (p + 8) INIT.2
      | Init_float32 f =>
          constructor
          · rw [LOAD]
            exact INIT.1
          · exact IH (p + 4) INIT.2
      | Init_float64 f =>
          constructor
          · rw [LOAD]
            exact INIT.1
          · exact IH (p + 8) INIT.2
      | Init_space n =>
          constructor
          · intro chunk q Hlo Hhi HALIGN
            rw [LOAD]
            exact INIT.1 chunk q Hlo Hhi HALIGN
          · exact IH (p + max n 0) INIT.2
      | Init_addrof symb ofs =>
          constructor
          · rcases INIT.1 with ⟨b', Hsym, Hload⟩
            refine ⟨b', Hsym, ?_⟩
            rw [LOAD]
            exact Hload
          · exact IH (p + size_chunk Mptr) INIT.2

@[rocq_alias Genv.globals_initialized]
def globals_initialized {F V : Type} (ge g : t F V) (m : mem) : Prop :=
  ∀ b gd, find_def g b = some gd →
    match gd with
    | Gfun _ =>
        Mem.perm m b 0 Cur Nonempty ∧
          ∀ ofs k p, Mem.perm m b ofs k p → ofs = 0 ∧ p = Nonempty
    | Gvar v =>
        Mem.range_perm m b 0 (init_data_list_size v.gvar_init)
          Cur (perm_globvar v) ∧
        (∀ ofs k p, Mem.perm m b ofs k p →
          (0 ≤ ofs ∧ ofs < init_data_list_size v.gvar_init) ∧
          perm_order (perm_globvar v) p) ∧
        (v.gvar_volatile = false →
          load_store_init_data ge m b 0 v.gvar_init) ∧
        (v.gvar_volatile = false →
          Mem.loadbytes m b 0 (init_data_list_size v.gvar_init) =
            some (bytes_of_init_data_list ge v.gvar_init))

@[rocq_alias Genv.alloc_global_initialized]
theorem alloc_global_initialized {F V : Type} (ge g : t F V)
    (m : mem) (id : ident) (gd : globdef F V) (m' : mem)
    (NEXT : g.genv_next = m.nextblock)
    (ALLOC : alloc_global ge m (id, gd) = some m')
    (INIT : globals_initialized ge g m) :
    globals_initialized ge (add_global g (id, gd)) m' ∧
      (add_global g (id, gd)).genv_next = m'.nextblock := by
  have NB := alloc_global_nextblock ge (id, gd) m m' ALLOC
  constructor
  · intro b0 gd0 FIND
    unfold find_def add_global at FIND
    rw [PTree.gsspec] at FIND
    split at FIND
    next EQ =>
      subst b0
      have HGD : gd0 = gd := Option.some.inj FIND.symm
      subst gd0
      cases gd with
      | Gfun f =>
          rcases Halloc : Mem.alloc m 0 1 with ⟨m1, b⟩
          simp only [alloc_global, Halloc] at ALLOC
          have RES := Mem.alloc_result m 0 1 m1 b Halloc
          have HB : g.genv_next = b := NEXT.trans RES.symm
          rw [HB]
          constructor
          · exact Mem.perm_drop_1 m1 b 0 1 Nonempty m' ALLOC
              0 Cur ⟨by omega, by omega⟩
          · intro ofs k p HP
            have OLD := Mem.perm_drop_4 m1 b 0 1 Nonempty m' ALLOC
              b ofs k p HP
            have RANGE := Mem.perm_alloc_3 m 0 1 m1 b Halloc ofs k p OLD
            have ORDER := Mem.perm_drop_2 m1 b 0 1 Nonempty m' ALLOC
              ofs k p RANGE HP
            constructor
            · omega
            · cases ORDER <;> rfl
      | Gvar v =>
          rcases Halloc : Mem.alloc m 0
              (init_data_list_size v.gvar_init) with ⟨m1, b⟩
          cases Hzeros : store_zeros m1 b 0
              (init_data_list_size v.gvar_init) with
          | none => simp [alloc_global, Halloc, Hzeros] at ALLOC
          | some m2 =>
              cases Hinit : store_init_data_list ge m2 b 0 v.gvar_init with
              | none => simp [alloc_global, Halloc, Hzeros, Hinit] at ALLOC
              | some m3 =>
                  simp only [alloc_global, Halloc, Hzeros, Hinit] at ALLOC
                  have RES := Mem.alloc_result m 0
                    (init_data_list_size v.gvar_init) m1 b Halloc
                  have HB : g.genv_next = b := NEXT.trans RES.symm
                  rw [HB]
                  have READABLE : v.gvar_volatile = false →
                      perm_order (perm_globvar v) Readable := by
                    intro NOTVOL
                    cases HRO : v.gvar_readonly with
                    | false =>
                        have HPERM : perm_globvar v = Writable := by
                          simp [perm_globvar, NOTVOL, HRO]
                        rw [HPERM]
                        exact perm_W_R
                    | true =>
                        have HPERM : perm_globvar v = Readable := by
                          simp [perm_globvar, NOTVOL, HRO]
                        rw [HPERM]
                        exact perm_refl Readable
                  constructor
                  · intro ofs Hlo Hhi
                    exact Mem.perm_drop_1 m3 b 0
                      (init_data_list_size v.gvar_init) (perm_globvar v)
                      m' ALLOC ofs Cur ⟨Hlo, Hhi⟩
                  · constructor
                    · intro ofs k p HP
                      have OLD3 := Mem.perm_drop_4 m3 b 0
                        (init_data_list_size v.gvar_init) (perm_globvar v)
                        m' ALLOC b ofs k p HP
                      have OLD2 := (store_init_data_list_perm ge k p b ofs
                        v.gvar_init b m2 0 m3 Hinit).mpr OLD3
                      have OLD1 := (store_zeros_perm k p b ofs m1 b 0
                        (init_data_list_size v.gvar_init) m2 Hzeros).mpr OLD2
                      have RANGE := Mem.perm_alloc_3 m 0
                        (init_data_list_size v.gvar_init) m1 b Halloc
                        ofs k p OLD1
                      have ORDER := Mem.perm_drop_2 m3 b 0
                        (init_data_list_size v.gvar_init) (perm_globvar v)
                        m' ALLOC ofs k p RANGE HP
                      exact ⟨RANGE, ORDER⟩
                    · constructor
                      · intro NOTVOL
                        have STORED := store_init_data_list_charact ge b
                          v.gvar_init m2 0 m3 Hinit
                          (store_zeros_read_as_zero m1 b 0
                            (init_data_list_size v.gvar_init) m2 Hzeros)
                        apply load_store_init_data_invariant ge m3 m' b
                        · intro chunk ofs
                          apply Mem.load_drop m3 b 0
                            (init_data_list_size v.gvar_init)
                            (perm_globvar v) m' ALLOC chunk b ofs
                          exact Or.inr (Or.inr (Or.inr (READABLE NOTVOL)))
                        · exact STORED
                      · intro NOTVOL
                        have DROP := Mem.loadbytes_drop m3 b 0
                          (init_data_list_size v.gvar_init)
                          (perm_globvar v) m' ALLOC b 0
                          (init_data_list_size v.gvar_init)
                          (Or.inr (Or.inr (Or.inr (READABLE NOTVOL))))
                        rw [DROP]
                        exact store_init_data_list_loadbytes ge b
                          v.gvar_init m2 0 m3 Hinit
                          (store_zeros_loadbytes m1 b 0
                            (init_data_list_size v.gvar_init) m2 Hzeros)
    next EQ =>
      have FINDOLD : find_def g b0 = some gd0 := FIND
      have UNCHANGED := alloc_global_unchanged ge
        (fun _ _ => True) m id gd m' ALLOC
      have VALID : Mem.valid_block m b0 := by
        unfold Mem.valid_block
        rw [← NEXT]
        exact g.genv_defs_range b0 gd0 FIND
      have OLD := INIT b0 gd0 FINDOLD
      cases gd0 with
      | Gfun f =>
          constructor
          · exact Mem.perm_unchanged_on (fun _ _ => True) m m' b0 0
              Cur Nonempty UNCHANGED trivial OLD.1
          · intro ofs k p HP
            apply OLD.2 ofs k p
            exact Mem.perm_unchanged_on_2 (fun _ _ => True) m m' b0 ofs
              k p UNCHANGED trivial VALID HP
      | Gvar v =>
          rcases OLD with ⟨RANGE, PERMS, LOADS, BYTES⟩
          constructor
          · intro ofs Hlo Hhi
            exact Mem.perm_unchanged_on (fun _ _ => True) m m' b0 ofs
              Cur (perm_globvar v) UNCHANGED trivial (RANGE ofs Hlo Hhi)
          · constructor
            · intro ofs k p HP
              apply PERMS ofs k p
              exact Mem.perm_unchanged_on_2 (fun _ _ => True) m m' b0 ofs
                k p UNCHANGED trivial VALID HP
            · constructor
              · intro NOTVOL
                apply load_store_init_data_invariant ge m m' b0
                · intro chunk ofs
                  exact Mem.load_unchanged_on_2 (fun _ _ => True) m m'
                    chunk b0 ofs (alloc_global_same_conc ge m m' (id, gd) ALLOC)
                    UNCHANGED VALID (by intros; trivial)
                · exact LOADS NOTVOL
              · intro NOTVOL
                apply Mem.loadbytes_unchanged_on (fun _ _ => True) m m'
                  b0 0 (init_data_list_size v.gvar_init)
                  (bytes_of_init_data_list ge v.gvar_init) UNCHANGED
                · intros
                  trivial
                · exact BYTES NOTVOL
  · change Pos.succ g.genv_next = m'.nextblock
    rw [NEXT]
    exact NB.symm

@[rocq_alias Genv.alloc_globals_initialized]
theorem alloc_globals_initialized {F V : Type} (ge : t F V)
    (gl : List (ident × globdef F V)) (g : t F V) (m m' : mem)
    (ALLOC : alloc_globals ge m gl = some m')
    (NEXT : g.genv_next = m.nextblock)
    (INIT : globals_initialized ge g m) :
    globals_initialized ge (add_globals g gl) m' := by
  induction gl generalizing g m m' with
  | nil =>
      simp only [alloc_globals, Option.some.injEq] at ALLOC
      subst m'
      exact INIT
  | cons idg gl IH =>
      simp only [alloc_globals] at ALLOC
      cases Hglobal : alloc_global ge m idg with
      | none => simp [Hglobal] at ALLOC
      | some m1 =>
          simp only [Hglobal] at ALLOC
          rcases idg with ⟨id, gd⟩
          have STEP := alloc_global_initialized ge g m id gd m1
            NEXT Hglobal INIT
          change globals_initialized ge
            (add_globals (add_global g (id, gd)) gl) m'
          exact IH (add_global g (id, gd)) m1 m' ALLOC STEP.2 STEP.1

@[rocq_alias Genv.alloc_globals_concrete]
theorem alloc_globals_concrete {F V : Type} (ge : t F V)
    (m1 : mem) (gl : List (ident × globdef F V)) (m2 : mem)
    (ALLOC : alloc_globals ge m1 gl = some m2) :
    m1.mem_concrete = m2.mem_concrete := by
  induction gl generalizing m1 m2 with
  | nil =>
      simp only [alloc_globals, Option.some.injEq] at ALLOC
      subst m2
      rfl
  | cons g gl IH =>
      simp only [alloc_globals] at ALLOC
      cases Hglobal : alloc_global ge m1 g with
      | none => simp [Hglobal] at ALLOC
      | some m3 =>
          simp only [Hglobal] at ALLOC
          exact (alloc_global_concrete ge m1 g m3 Hglobal).symm.trans
            (IH m3 m2 ALLOC)

@[rocq_alias Genv.init_mem_logical]
theorem init_mem_logical {F V : Type} (p : program F V) (m : mem)
    (b : block) (INIT : init_mem p = some m) :
    PTree.get b m.mem_concrete = none := by
  unfold init_mem at INIT
  have HCONC := alloc_globals_concrete (globalenv p) Mem.empty
    p.prog_defs m INIT
  rw [← HCONC]
  exact PTree.gempty b

@[rocq_alias Genv.init_mem_genv_next]
theorem init_mem_genv_next {F V : Type} (p : program F V) (m : mem)
    (INIT : init_mem p = some m) :
    (globalenv p).genv_next = m.nextblock := by
  unfold init_mem at INIT
  have HALLOC := alloc_globals_nextblock (globalenv p) p.prog_defs
    Mem.empty m INIT
  have HGENV := genv_next_add_globals p.prog_defs
    (empty_genv (F := F) (V := V) p.prog_public)
  change (globalenv p).genv_next = advance_next p.prog_defs Pos.xH at HGENV
  change m.nextblock = advance_next p.prog_defs Pos.xH at HALLOC
  exact HGENV.trans HALLOC.symm

@[rocq_alias Genv.find_symbol_not_fresh]
theorem find_symbol_not_fresh {F V : Type} (p : program F V)
    (id : ident) (b : block) (m : mem) (INIT : init_mem p = some m)
    (FIND : find_symbol (globalenv p) id = some b) :
    Mem.valid_block m b := by
  unfold Mem.valid_block
  rw [← init_mem_genv_next p m INIT]
  exact (globalenv p).genv_symb_range id b FIND

@[rocq_alias Genv.find_def_not_fresh]
theorem find_def_not_fresh {F V : Type} (p : program F V)
    (b : block) (g : globdef F V) (m : mem) (INIT : init_mem p = some m)
    (FIND : find_def (globalenv p) b = some g) :
    Mem.valid_block m b := by
  unfold Mem.valid_block
  rw [← init_mem_genv_next p m INIT]
  exact (globalenv p).genv_defs_range b g FIND

@[rocq_alias Genv.find_funct_ptr_not_fresh]
theorem find_funct_ptr_not_fresh {F V : Type} (p : program F V)
    (b : block) (f : F) (m : mem) (INIT : init_mem p = some m)
    (FIND : find_funct_ptr (globalenv p) b = some f) :
    Mem.valid_block m b := by
  apply find_def_not_fresh p b (Gfun f) m INIT
  exact (find_funct_ptr_iff (globalenv p) b f).mp FIND

@[rocq_alias Genv.find_var_info_not_fresh]
theorem find_var_info_not_fresh {F V : Type} (p : program F V)
    (b : block) (gv : globvar V) (m : mem) (INIT : init_mem p = some m)
    (FIND : find_var_info (globalenv p) b = some gv) :
    Mem.valid_block m b := by
  apply find_def_not_fresh p b (Gvar gv) m INIT
  exact (find_var_info_iff (globalenv p) b gv).mp FIND

@[rocq_alias Genv.init_mem_characterization_gen]
theorem init_mem_characterization_gen {F V : Type} (p : program F V)
    (m : mem) (INIT : init_mem p = some m) :
    globals_initialized (globalenv p) (globalenv p) m := by
  apply alloc_globals_initialized (globalenv p) p.prog_defs
    (empty_genv p.prog_public) Mem.empty m INIT
  · rfl
  · intro b gd FIND
    unfold find_def empty_genv at FIND
    rw [PTree.gempty] at FIND
    contradiction

@[rocq_alias Genv.init_mem_characterization]
theorem init_mem_characterization {F V : Type} (p : program F V)
    (b : block) (gv : globvar V) (m : mem)
    (FIND : find_var_info (globalenv p) b = some gv)
    (INIT : init_mem p = some m) :
    Mem.range_perm m b 0 (init_data_list_size gv.gvar_init)
        Cur (perm_globvar gv) ∧
      (∀ ofs k q, Mem.perm m b ofs k q →
        (0 ≤ ofs ∧ ofs < init_data_list_size gv.gvar_init) ∧
          perm_order (perm_globvar gv) q) ∧
      (gv.gvar_volatile = false →
        load_store_init_data (globalenv p) m b 0 gv.gvar_init) ∧
      (gv.gvar_volatile = false →
        Mem.loadbytes m b 0 (init_data_list_size gv.gvar_init) =
          some (bytes_of_init_data_list (globalenv p) gv.gvar_init)) := by
  have DEF := (find_var_info_iff (globalenv p) b gv).mp FIND
  have ALL := init_mem_characterization_gen p m INIT
  exact ALL b (Gvar gv) DEF

@[rocq_alias Genv.init_mem_characterization_2]
theorem init_mem_characterization_2 {F V : Type} (p : program F V)
    (b : block) (fd : F) (m : mem)
    (FIND : find_funct_ptr (globalenv p) b = some fd)
    (INIT : init_mem p = some m) :
    Mem.perm m b 0 Cur Nonempty ∧
      ∀ ofs k q, Mem.perm m b ofs k q → ofs = 0 ∧ q = Nonempty := by
  have DEF := (find_funct_ptr_iff (globalenv p) b fd).mp FIND
  have ALL := init_mem_characterization_gen p m INIT
  exact ALL b (Gfun fd) DEF

/-! ## Commutation with program transformations -/

@[rocq_alias Genv.match_genvs]
structure match_genvs {A B V W : Type}
    (R : globdef A V → globdef B W → Prop)
    (ge1 : t A V) (ge2 : t B W) : Prop where
  mge_next : ge2.genv_next = ge1.genv_next
  mge_symb : ∀ id,
    PTree.get id ge2.genv_symb = PTree.get id ge1.genv_symb
  mge_defs : ∀ b,
    option_rel R (PTree.get b ge1.genv_defs) (PTree.get b ge2.genv_defs)

@[rocq_alias Genv.add_global_match]
theorem add_global_match {A B V W : Type}
    (R : globdef A V → globdef B W → Prop)
    (ge1 : t A V) (ge2 : t B W) (id : ident)
    (g1 : globdef A V) (g2 : globdef B W)
    (MATCH : match_genvs R ge1 ge2) (REL : R g1 g2) :
    match_genvs R (add_global ge1 (id, g1))
      (add_global ge2 (id, g2)) := by
  constructor
  · exact congrArg Pos.succ MATCH.mge_next
  · intro id'
    dsimp only [add_global]
    rw [PTree.gsspec, PTree.gsspec]
    by_cases EQ : id' = id
    · rw [if_pos EQ, if_pos EQ]
      exact congrArg some MATCH.mge_next
    · rw [if_neg EQ, if_neg EQ]
      exact MATCH.mge_symb id'
  · intro b
    dsimp only [add_global]
    rw [PTree.gsspec, PTree.gsspec]
    by_cases EQ : b = ge1.genv_next
    · rw [if_pos EQ]
      have EQ2 : b = ge2.genv_next := EQ.trans MATCH.mge_next.symm
      rw [if_pos EQ2]
      exact option_rel_some g1 g2 REL
    · rw [if_neg EQ]
      have EQ2 : b ≠ ge2.genv_next := by
        intro H
        apply EQ
        exact H.trans MATCH.mge_next
      rw [if_neg EQ2]
      exact MATCH.mge_defs b

@[rocq_alias Genv.add_globals_match]
theorem add_globals_match {A B V W : Type}
    (R : globdef A V → globdef B W → Prop)
    (gl1 : List (ident × globdef A V))
    (gl2 : List (ident × globdef B W))
    (RELS : List.Forall₂
      (fun idg1 idg2 => idg1.1 = idg2.1 ∧ R idg1.2 idg2.2)
      gl1 gl2) (ge1 : t A V) (ge2 : t B W)
    (MATCH : match_genvs R ge1 ge2) :
    match_genvs R (add_globals ge1 gl1) (add_globals ge2 gl2) := by
  induction RELS generalizing ge1 ge2 with
  | nil => exact MATCH
  | @cons idg1 idg2 gl1 gl2 HREL _ IH =>
      rcases idg1 with ⟨id1, g1⟩
      rcases idg2 with ⟨id2, g2⟩
      rcases HREL with ⟨HID, HG⟩
      change id1 = id2 at HID
      change R g1 g2 at HG
      subst id2
      apply IH
      exact add_global_match R ge1 ge2 id1 g1 g2 MATCH HG

section MATCH_PROGRAMS

variable {C F1 V1 F2 V2 : Type}
variable [Linker C] [Linker F1] [Linker V1]
variable (match_fundef : C → F1 → F2 → Prop)
variable (match_varinfo : V1 → V2 → Prop)
variable (ctx : C) (p : program F1 V1) (tp : program F2 V2)
variable (progmatch :
  match_program_gen match_fundef match_varinfo ctx p tp)

include progmatch in
@[rocq_alias Genv.globalenvs_match]
theorem globalenvs_match :
    match_genvs (match_globdef match_fundef match_varinfo ctx)
      (globalenv p) (globalenv tp) := by
  unfold globalenv
  apply add_globals_match
    (match_globdef match_fundef match_varinfo ctx)
      p.prog_defs tp.prog_defs progmatch.1
  constructor
  · rfl
  · intro id
    rfl
  · intro b
    dsimp only [empty_genv]
    rw [PTree.gempty, PTree.gempty]
    exact option_rel_none

include progmatch in
@[rocq_alias Genv.find_def_match_2]
theorem find_def_match_2 (b : block) :
    option_rel (match_globdef match_fundef match_varinfo ctx)
      (find_def (globalenv p) b) (find_def (globalenv tp) b) := by
  exact (globalenvs_match match_fundef match_varinfo ctx p tp progmatch).mge_defs b

include progmatch in
@[rocq_alias Genv.find_def_match]
theorem find_def_match (b : block) (g : globdef F1 V1)
    (FIND : find_def (globalenv p) b = some g) :
    ∃ tg, find_def (globalenv tp) b = some tg ∧
      match_globdef match_fundef match_varinfo ctx g tg := by
  have REL := find_def_match_2 match_fundef match_varinfo ctx p tp progmatch b
  rw [FIND] at REL
  cases TFIND : find_def (globalenv tp) b with
  | none =>
      rw [TFIND] at REL
      cases REL
  | some tg =>
      rw [TFIND] at REL
      cases REL with
      | option_rel_some _ _ HG => exact ⟨tg, rfl, HG⟩

include progmatch in
@[rocq_alias Genv.find_funct_ptr_match]
theorem find_funct_ptr_match (b : block) (f : F1)
    (FIND : find_funct_ptr (globalenv p) b = some f) :
    ∃ cunit tf, find_funct_ptr (globalenv tp) b = some tf ∧
      match_fundef cunit f tf ∧ linkorder cunit ctx := by
  have DEF : find_def (globalenv p) b = some (Gfun f) :=
    (find_funct_ptr_iff (globalenv p) b f).mp FIND
  rcases find_def_match match_fundef match_varinfo ctx p tp progmatch
      b (Gfun f) DEF with ⟨tg, TDEF, MATCH⟩
  cases MATCH with
  | match_globdef_fun cunit f tf ORDER FMATCH =>
      exact ⟨cunit, tf,
        (find_funct_ptr_iff (globalenv tp) b tf).mpr TDEF,
        FMATCH, ORDER⟩

include progmatch in
@[rocq_alias Genv.find_funct_match]
theorem find_funct_match (v : val) (f : F1)
    (FIND : find_funct (globalenv p) v = some f) :
    ∃ cunit tf, find_funct (globalenv tp) v = some tf ∧
      match_fundef cunit f tf ∧ linkorder cunit ctx := by
  rcases find_funct_inv (globalenv p) v f FIND with ⟨b, EQ⟩
  subst v
  rw [find_funct_find_funct_ptr] at FIND ⊢
  exact find_funct_ptr_match match_fundef match_varinfo ctx p tp
    progmatch b f FIND

include progmatch in
@[rocq_alias Genv.find_symbol_match]
theorem find_symbol_match (s : ident) :
    find_symbol (globalenv tp) s = find_symbol (globalenv p) s := by
  exact (globalenvs_match match_fundef match_varinfo ctx p tp progmatch).mge_symb s

include progmatch in
@[rocq_alias Genv.senv_match]
theorem senv_match :
    Senv.equiv (to_senv (globalenv p)) (to_senv (globalenv tp)) := by
  constructor
  · exact find_symbol_match match_fundef match_varinfo ctx p tp progmatch
  · constructor
    · intro id
      change public_symbol (globalenv tp) id =
        public_symbol (globalenv p) id
      unfold public_symbol
      rw [find_symbol_match match_fundef match_varinfo ctx p tp progmatch]
      rw [globalenv_public, globalenv_public, progmatch.2.2]
    · intro b
      change block_is_volatile (globalenv tp) b =
        block_is_volatile (globalenv p) b
      have REL :=
        (globalenvs_match match_fundef match_varinfo ctx p tp progmatch).mge_defs b
      unfold block_is_volatile find_var_info find_def
      cases H1 : PTree.get b (globalenv p).genv_defs with
      | none =>
          cases H2 : PTree.get b (globalenv tp).genv_defs with
          | none => rfl
          | some g2 =>
              rw [H1, H2] at REL
              cases REL
      | some g1 =>
          cases H2 : PTree.get b (globalenv tp).genv_defs with
          | none =>
              rw [H1, H2] at REL
              cases REL
          | some g2 =>
              rw [H1, H2] at REL
              cases REL with
              | option_rel_some _ _ HG =>
                  cases HG with
                  | match_globdef_fun cunit f1 f2 ORDER FMATCH => rfl
                  | match_globdef_var v1 v2 HMATCH =>
                      cases HMATCH
                      rfl

include progmatch in
@[rocq_alias Genv.store_init_data_list_match]
theorem store_init_data_list_match (idl : List init_data) (m : mem)
    (b : block) (ofs : _root_.Int) (m' : mem)
    (STORE : store_init_data_list (globalenv p) m b ofs idl = some m') :
    store_init_data_list (globalenv tp) m b ofs idl = some m' := by
  induction idl generalizing m ofs with
  | nil => exact STORE
  | cons init idl IH =>
      simp only [store_init_data_list] at STORE ⊢
      cases HSRC : store_init_data (globalenv p) m b ofs init with
      | none =>
          rw [HSRC] at STORE
          contradiction
      | some m1 =>
          rw [HSRC] at STORE
          have HTGT : store_init_data (globalenv tp) m b ofs init =
              some m1 := by
            cases init <;> simp only [store_init_data] at HSRC ⊢
            all_goals try exact HSRC
            case Init_addrof symb delta =>
              rw [find_symbol_match match_fundef match_varinfo ctx p tp
                progmatch symb]
              exact HSRC
          rw [HTGT]
          exact IH m1 (ofs + init_data_size init) STORE

include progmatch in
@[rocq_alias Genv.alloc_globals_match]
theorem alloc_globals_match
    (gl1 : List (ident × globdef F1 V1))
    (gl2 : List (ident × globdef F2 V2))
    (MATCH : List.Forall₂
      (match_ident_globdef match_fundef match_varinfo ctx) gl1 gl2)
    (m m' : mem)
    (ALLOC : alloc_globals (globalenv p) m gl1 = some m') :
    alloc_globals (globalenv tp) m gl2 = some m' := by
  induction MATCH generalizing m with
  | nil => exact ALLOC
  | @cons g1 g2 gl1 gl2 HEAD TAIL IH =>
      simp only [alloc_globals] at ALLOC ⊢
      cases HSRC : alloc_global (globalenv p) m g1 with
      | none =>
          rw [HSRC] at ALLOC
          contradiction
      | some m1 =>
          rw [HSRC] at ALLOC
          have HTGT : alloc_global (globalenv tp) m g2 = some m1 := by
            rcases g1 with ⟨id1, gd1⟩
            rcases g2 with ⟨id2, gd2⟩
            rcases HEAD with ⟨HID, HGD⟩
            change id1 = id2 at HID
            subst id2
            cases HGD with
            | match_globdef_fun cunit f1 f2 ORDER FMATCH =>
                simpa only [alloc_global] using HSRC
            | match_globdef_var v1 v2 VMATCH =>
                cases VMATCH with
                | match_globvar_intro i1 i2 init ro vo INFO =>
                    simp only [alloc_global] at HSRC ⊢
                    cases HALLOC : Mem.alloc m 0
                        (init_data_list_size init) with
                    | mk m2 b =>
                        simp only [HALLOC] at HSRC ⊢
                        cases HZERO : store_zeros m2 b 0
                            (init_data_list_size init) with
                        | none =>
                            rw [HZERO] at HSRC
                            contradiction
                        | some m3 =>
                            rw [HZERO] at HSRC
                            simp only at HSRC ⊢
                            cases HINIT : store_init_data_list
                                (globalenv p) m3 b 0 init with
                            | none =>
                                rw [HINIT] at HSRC
                                contradiction
                            | some m4 =>
                                rw [HINIT] at HSRC
                                have TINIT := store_init_data_list_match
                                  match_fundef match_varinfo ctx p tp
                                  progmatch init m3 b 0 m4 HINIT
                                rw [TINIT]
                                exact HSRC
          rw [HTGT]
          exact IH m1 ALLOC

include progmatch in
@[rocq_alias Genv.init_mem_match]
theorem init_mem_match (m : mem) (INIT : init_mem p = some m) :
    init_mem tp = some m := by
  unfold init_mem at INIT ⊢
  exact alloc_globals_match match_fundef match_varinfo ctx p tp progmatch
    p.prog_defs tp.prog_defs progmatch.1 Mem.empty m INIT

end MATCH_PROGRAMS

/-! ### Compatibility of initial memory with flat self-injection -/

@[rocq_alias Genv.store_zeros_neutral]
theorem store_zeros_neutral (thr : block) (m : mem) (b : block)
    (p n : _root_.Int) (m' : mem)
    (NEUTRAL : Mem.inject_neutral thr m) (VALID : Plt b thr)
    (STORE : store_zeros m b p n = some m') :
    Mem.inject_neutral thr m' := by
  unfold store_zeros at STORE
  let rec go (count : Nat) (m : mem) (p : _root_.Int)
      (NEUTRAL : Mem.inject_neutral thr m)
      (STORE : store_zeros_nat m b p count = some m') :
      Mem.inject_neutral thr m' := by
    cases count with
    | zero =>
        simp only [store_zeros_nat, Option.some.injEq] at STORE
        subst m'
        exact NEUTRAL
    | succ count =>
        simp only [store_zeros_nat] at STORE
        cases FIRST : Mem.store Mint8unsigned m b p Vzero with
        | none => simp [FIRST] at STORE
        | some m1 =>
            simp only [FIRST, Option.bind_some] at STORE
            apply go count m1 (p + 1)
            · exact Mem.store_inject_neutral Mint8unsigned m b p Vzero m1
                thr FIRST NEUTRAL VALID (Val.inject_int _)
            · exact STORE
  exact go n.toNat m p NEUTRAL STORE

@[rocq_alias Genv.store_init_data_neutral]
theorem store_init_data_neutral {F V : Type} (ge : t F V) (thr : block)
    (symb_inject : ∀ id b, find_symbol ge id = some b → Plt b thr)
    (m : mem) (b : block) (p : _root_.Int) (id : init_data) (m' : mem)
    (NEUTRAL : Mem.inject_neutral thr m) (VALID : Plt b thr)
    (STORE : store_init_data ge m b p id = some m') :
    Mem.inject_neutral thr m' := by
  cases id with
  | Init_int8 i =>
      exact Mem.store_inject_neutral Mint8unsigned m b p (Vint i) m'
        thr STORE NEUTRAL VALID (Val.inject_int i)
  | Init_int16 i =>
      exact Mem.store_inject_neutral Mint16unsigned m b p (Vint i) m'
        thr STORE NEUTRAL VALID (Val.inject_int i)
  | Init_int32 i =>
      exact Mem.store_inject_neutral Mint32 m b p (Vint i) m'
        thr STORE NEUTRAL VALID (Val.inject_int i)
  | Init_int64 i =>
      exact Mem.store_inject_neutral Mint64 m b p (Vlong i) m'
        thr STORE NEUTRAL VALID (Val.inject_long i)
  | Init_float32 f =>
      exact Mem.store_inject_neutral Mfloat32 m b p (Vsingle f) m'
        thr STORE NEUTRAL VALID (Val.inject_single f)
  | Init_float64 f =>
      exact Mem.store_inject_neutral Mfloat64 m b p (Vfloat f) m'
        thr STORE NEUTRAL VALID (Val.inject_float f)
  | Init_space n =>
      simp only [store_init_data, Option.some.injEq] at STORE
      subst m'
      exact NEUTRAL
  | Init_addrof symb ofs =>
      simp only [store_init_data] at STORE
      cases FIND : find_symbol ge symb with
      | none => simp [FIND] at STORE
      | some b' =>
          simp only [FIND] at STORE
          have TEST : Pos.ltb b' thr = true := by
            unfold Pos.ltb
            exact decide_eq_true (symb_inject symb b' FIND)
          have MAP : Mem.flat_inj thr b' = some (b', 0) := by
            simp [Mem.flat_inj, TEST]
          have VALUE : Val.inject (Mem.flat_inj thr)
              (Vptr b' ofs) (Vptr b' ofs) := by
            apply Val.inject_ptr b' ofs b' ofs 0 MAP
            have REPR_ZERO : Ptrofs.repr 0 = Ptrofs.zero := rfl
            rw [REPR_ZERO, Ptrofs.add_zero]
          exact Mem.store_inject_neutral Mptr m b p (Vptr b' ofs) m'
            thr STORE NEUTRAL VALID VALUE

@[rocq_alias Genv.store_init_data_list_neutral]
theorem store_init_data_list_neutral {F V : Type} (ge : t F V)
    (thr : block)
    (symb_inject : ∀ id b, find_symbol ge id = some b → Plt b thr)
    (b : block) (idl : List init_data) (m : mem) (p : _root_.Int)
    (m' : mem) (NEUTRAL : Mem.inject_neutral thr m)
    (VALID : Plt b thr)
    (STORE : store_init_data_list ge m b p idl = some m') :
    Mem.inject_neutral thr m' := by
  induction idl generalizing m p with
  | nil =>
      simp only [store_init_data_list, Option.some.injEq] at STORE
      subst m'
      exact NEUTRAL
  | cons id idl IH =>
      simp only [store_init_data_list] at STORE
      cases FIRST : store_init_data ge m b p id with
      | none => simp [FIRST] at STORE
      | some m1 =>
          simp only [FIRST] at STORE
          have NEUTRAL1 : Mem.inject_neutral thr m1 :=
            store_init_data_neutral ge thr symb_inject m b p id m1
              NEUTRAL VALID FIRST
          exact IH m1 (p + init_data_size id) NEUTRAL1 STORE

@[rocq_alias Genv.alloc_global_neutral]
theorem alloc_global_neutral {F V : Type} (ge : t F V) (thr : block)
    (symb_inject : ∀ id b, find_symbol ge id = some b → Plt b thr)
    (idg : ident × globdef F V) (m m' : mem)
    (ALLOC : alloc_global ge m idg = some m')
    (NEUTRAL : Mem.inject_neutral thr m)
    (NEXT : Plt m.nextblock thr) :
    Mem.inject_neutral thr m' := by
  rcases idg with ⟨id, gd⟩
  cases gd with
  | Gfun f =>
      rcases ALLOC0 : Mem.alloc m 0 1 with ⟨m1, b⟩
      simp only [alloc_global, ALLOC0] at ALLOC
      have VALID : Plt b thr := by
        rw [Mem.alloc_result m 0 1 m1 b ALLOC0]
        exact NEXT
      have NEUTRAL1 : Mem.inject_neutral thr m1 :=
        Mem.alloc_inject_neutral thr m 0 1 b m1 ALLOC0 NEUTRAL NEXT
      exact Mem.drop_inject_neutral m1 b 0 1 Nonempty m' thr
        ALLOC NEUTRAL1 VALID
  | Gvar v =>
      rcases ALLOC0 : Mem.alloc m 0
          (init_data_list_size v.gvar_init) with ⟨m1, b⟩
      cases ZEROS : store_zeros m1 b 0
          (init_data_list_size v.gvar_init) with
      | none => simp [alloc_global, ALLOC0, ZEROS] at ALLOC
      | some m2 =>
          cases INIT : store_init_data_list ge m2 b 0 v.gvar_init with
          | none => simp [alloc_global, ALLOC0, ZEROS, INIT] at ALLOC
          | some m3 =>
              simp only [alloc_global, ALLOC0, ZEROS, INIT] at ALLOC
              have VALID : Plt b thr := by
                rw [Mem.alloc_result m 0
                  (init_data_list_size v.gvar_init) m1 b ALLOC0]
                exact NEXT
              have NEUTRAL1 : Mem.inject_neutral thr m1 :=
                Mem.alloc_inject_neutral thr m 0
                  (init_data_list_size v.gvar_init) b m1 ALLOC0
                  NEUTRAL NEXT
              have NEUTRAL2 : Mem.inject_neutral thr m2 :=
                store_zeros_neutral thr m1 b 0
                  (init_data_list_size v.gvar_init) m2 NEUTRAL1 VALID ZEROS
              have NEUTRAL3 : Mem.inject_neutral thr m3 :=
                store_init_data_list_neutral ge thr symb_inject b
                  v.gvar_init m2 0 m3 NEUTRAL2 VALID INIT
              exact Mem.drop_inject_neutral m3 b 0
                (init_data_list_size v.gvar_init) (perm_globvar v) m' thr
                ALLOC NEUTRAL3 VALID

@[rocq_alias Genv.advance_next_le]
theorem advance_next_le {F V : Type}
    (gl : List (ident × globdef F V)) (x : Pos) :
    Ple x (advance_next gl x) := by
  induction gl generalizing x with
  | nil =>
      exact Ple_refl x
  | cons g gl IH =>
      change Ple x (advance_next gl (Pos.succ x))
      exact Ple_trans x (Pos.succ x) (advance_next gl (Pos.succ x))
        (Ple_succ x) (IH (Pos.succ x))

@[rocq_alias Genv.alloc_globals_neutral]
theorem alloc_globals_neutral {F V : Type} (ge : t F V) (thr : block)
    (symb_inject : ∀ id b, find_symbol ge id = some b → Plt b thr)
    (gl : List (ident × globdef F V)) (m m' : mem)
    (ALLOC : alloc_globals ge m gl = some m')
    (NEUTRAL : Mem.inject_neutral thr m)
    (NEXT : Ple m'.nextblock thr) :
    Mem.inject_neutral thr m' := by
  induction gl generalizing m with
  | nil =>
      simp only [alloc_globals, Option.some.injEq] at ALLOC
      subst m'
      exact NEUTRAL
  | cons g gl IH =>
      have FINAL_NEXT :
          m'.nextblock = advance_next (g :: gl) m.nextblock :=
        alloc_globals_nextblock ge (g :: gl) m m' ALLOC
      have SUCC_LE : Ple (Pos.succ m.nextblock) m'.nextblock := by
        rw [FINAL_NEXT]
        change Ple (Pos.succ m.nextblock)
          (advance_next gl (Pos.succ m.nextblock))
        exact advance_next_le gl (Pos.succ m.nextblock)
      have OLD_NEXT : Plt m.nextblock thr := by
        have TO_BOUND : Ple (Pos.succ m.nextblock) thr :=
          Ple_trans (Pos.succ m.nextblock) m'.nextblock thr SUCC_LE NEXT
        exact Plt_Ple_trans m.nextblock (Pos.succ m.nextblock) thr
          (Plt_succ m.nextblock) TO_BOUND
      simp only [alloc_globals] at ALLOC
      cases FIRST : alloc_global ge m g with
      | none => simp [FIRST] at ALLOC
      | some m1 =>
          simp only [FIRST] at ALLOC
          have NEUTRAL1 : Mem.inject_neutral thr m1 :=
            alloc_global_neutral ge thr symb_inject g m m1 FIRST
              NEUTRAL OLD_NEXT
          exact IH m1 ALLOC NEUTRAL1

@[rocq_alias Genv.initmem_inject]
theorem initmem_inject {F V : Type} (p : program F V) (m : mem)
    (INIT : init_mem p = some m) :
    Mem.inject (Mem.flat_inj m.nextblock) m m := by
  have INITMEM : init_mem p = some m := INIT
  unfold init_mem at INIT
  apply Mem.neutral_inject m
  apply alloc_globals_neutral (globalenv p) m.nextblock
    (fun id b FIND => find_symbol_not_fresh p id b m INITMEM FIND)
    p.prog_defs Mem.empty m
  · exact INIT
  · exact Mem.empty_inject_neutral m.nextblock
  · exact Ple_refl m.nextblock

@[rocq_alias Genv.capture_same_perm]
theorem capture_same_perm (m m' : mem) (b : block) (addr : _root_.Int)
    (CAP : Mem.capture m b addr m') (b1 : block) (ofs : _root_.Int)
    (k : perm_kind) (p : permission) :
    Mem.perm m b1 ofs k p ↔ Mem.perm m' b1 ofs k p := by
  cases CAP with
  | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
      unfold Mem.perm
      rw [ACCESS]

@[rocq_alias Genv.capture_same_range_perm]
theorem capture_same_range_perm (m m' : mem) (b : block)
    (addr : _root_.Int) (CAP : Mem.capture m b addr m')
    (b1 : block) (lo hi : _root_.Int) (k : perm_kind)
    (p : permission) :
    Mem.range_perm m b1 lo hi k p ↔
      Mem.range_perm m' b1 lo hi k p := by
  constructor
  · intro RANGE i LOWER UPPER
    exact (capture_same_perm m m' b addr CAP b1 i k p).mp
      (RANGE i LOWER UPPER)
  · intro RANGE i LOWER UPPER
    exact (capture_same_perm m m' b addr CAP b1 i k p).mpr
      (RANGE i LOWER UPPER)

@[rocq_alias Genv.flat_inj_capture_inject]
theorem flat_inj_capture_inject (m : mem) (b : block)
    (addr : _root_.Int) (m' : mem)
    (INJECT : Mem.inject (Mem.flat_inj m.nextblock) m m)
    (CAP : Mem.capture m b addr m') :
    Mem.inject (Mem.flat_inj m'.nextblock) m' m' := by
  apply Mem.neutral_inject m'
  unfold Mem.inject_neutral
  rw [Mem.nextblock_capture CAP]
  have OLD := INJECT.mi_inj
  have CAP_COPY := CAP
  cases CAP_COPY with
  | capture_intro VALID CONTENTS ACCESS NEXTBLOCK CAPTURED PREVADDR =>
      refine {
        mi_perm := ?_
        mi_align := ?_
        mi_memval := ?_
      }
      · intro b1 b2 delta ofs k p MAP PERM
        have SOURCE_PERM : Mem.perm m b1 ofs k p :=
          (capture_same_perm m m' b addr CAP b1 ofs k p).mpr PERM
        have TARGET_PERM := OLD.mi_perm b1 b2 delta ofs k p MAP
          SOURCE_PERM
        exact (capture_same_perm m m' b addr CAP b2 (ofs + delta)
          k p).mp TARGET_PERM
      · intro b1 b2 delta chunk ofs p MAP RANGE
        have SOURCE_RANGE : Mem.range_perm m b1 ofs
            (ofs + size_chunk chunk) Max p :=
          (capture_same_range_perm m m' b addr CAP b1 ofs
            (ofs + size_chunk chunk) Max p).mpr RANGE
        exact OLD.mi_align b1 b2 delta chunk ofs p MAP SOURCE_RANGE
      · intro b1 ofs b2 delta MAP PERM
        have SOURCE_PERM : Mem.perm m b1 ofs Cur Readable :=
          (capture_same_perm m m' b addr CAP b1 ofs Cur Readable).mpr
            PERM
        rw [← CONTENTS]
        exact OLD.mi_memval b1 ofs b2 delta MAP SOURCE_PERM

@[rocq_alias Genv.initmem_capture_inject]
theorem initmem_capture_inject {F V : Type} (p : program F V)
    (m : mem) (b : block) (addr : _root_.Int) (m' : mem)
    (INIT : init_mem p = some m) (CAP : Mem.capture m b addr m') :
    Mem.inject (Mem.flat_inj m'.nextblock) m' m' := by
  exact flat_inj_capture_inject m b addr m' (initmem_inject p m INIT) CAP

@[rocq_alias Genv.flat_inj_capture_list_inject]
theorem flat_inj_capture_list_inject (m : mem) (bs : List block)
    (addrs : List _root_.Int) (m' : mem)
    (INJECT : Mem.inject (Mem.flat_inj m.nextblock) m m)
    (CAP : Mem.capture_list m bs addrs m') :
    Mem.inject (Mem.flat_inj m'.nextblock) m' m' := by
  induction CAP with
  | capture_list_nil => exact INJECT
  | capture_list_cons m1 b addr m2 bs addrs m3 CAP CAPLIST IH =>
      apply IH
      exact flat_inj_capture_inject m1 b addr m2 INJECT CAP

@[rocq_alias Genv.initmem_capture_list_inject]
theorem initmem_capture_list_inject {F V : Type} (p : program F V)
    (m : mem) (bs : List block) (addrs : List _root_.Int) (m' : mem)
    (INIT : init_mem p = some m)
    (CAP : Mem.capture_list m bs addrs m') :
    Mem.inject (Mem.flat_inj m'.nextblock) m' m' := by
  exact flat_inj_capture_list_inject m bs addrs m'
    (initmem_inject p m INIT) CAP

end Genv

end ClightPlus
