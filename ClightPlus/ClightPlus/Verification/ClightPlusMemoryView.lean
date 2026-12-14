module
public import ClightPlus.Verification.ClightPlusResourceView
public import ClightPlus.Mem.ClightPlusMemA
@[expose] public section
namespace ClightPlus.ClightMemoryView
open CRIS Iris BI Iris.Std
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]

/-- One liveness token per allocation, with a separately indexed byte ownership bundle. -/
def array {A : Type} (m : metadata) (tg : tag) (ql : Iris.Std.Qp) (base : val) (q : Iris.Std.Qp)
    (address : Nat → val) (bytes : A → List memval) (xs : List A) : iProp «Σ» :=
  iprop(is_alive m tg ql base ∗ [∗list] i ↦ x ∈ xs, points_to (address i) m (bytes x) q)

theorem array_focus {A : Type} m tg ql base q address bytes (xs : List A) i x
    (AT : xs[i]? = some x) :
    array («Σ» := «Σ») m tg ql base q address bytes xs ⊢
      iprop(is_alive m tg ql base ∗ points_to (address i) m (bytes x) q ∗
        (∀ y, is_alive m tg ql base ∗ points_to (address i) m (bytes y) q -∗
          array m tg ql base q address bytes (xs.set i y))) := by
  unfold array
  iintro ⟨LIVE, ARRAY⟩
  ihave ⟨CELL, CLOSE⟩ := BigSepL.bigSepL_insert_acc AT $$ ARRAY
  isplitl [LIVE]
  · iexact LIVE
  · isplitl [CELL]
    · iexact CELL
    · iintro %y ⟨LIVE, CELL⟩
      isplitl [LIVE]
      · iexact LIVE
      · iapply CLOSE $$ CELL

theorem borrow_bytes m p bytes q r :
    (points_to p m bytes (q + r) : iProp «Σ») ⊢
      iprop(points_to p m bytes q ∗ (points_to p m bytes q -∗ points_to p m bytes (q + r))) := by
  iintro POINTS
  ihave ⟨ACTIVE, REST⟩ := (points_to_ownership p bytes m q r).1 $$ POINTS
  isplitl [ACTIVE]
  · iexact ACTIVE
  · iintro ACTIVE
    iapply (points_to_ownership p bytes m q r).2
    iframe

theorem borrow_half m p bytes :
    (points_to p m bytes 1 : iProp «Σ») ⊢
      iprop(points_to p m bytes (1 / 2) ∗
        (points_to p m bytes (1 / 2) -∗ points_to p m bytes 1)) := by
  simpa only [Iris.Std.Qp.half_half] using borrow_bytes («Σ» := «Σ») m p bytes (1 / 2) (1 / 2)

theorem bytes_prefix m p q first rest :
    (points_to p m (first ++ rest) q : iProp «Σ») ⊢
      iprop(points_to p m first q ∗ (points_to p m first q -∗ points_to p m (first ++ rest) q)) := by
  iintro POINTS
  ihave ⟨FIRST, REST⟩ := (points_to_cs p first rest m q).1 $$ POINTS
  isplitl [FIRST]
  · iexact FIRST
  · iintro FIRST
    iapply (points_to_cs p first rest m q).2
    iframe

theorem live_pointer_facts m tg q b :
    (is_alive m tg q (Vptr b Ptrofs.zero) : iProp «Σ») ⊢
      iprop(⌜m.blk = some b ∧ weak_valid m Ptrofs.zero⌝) := by
  iintro LIVE
  ihave %ZERO := live_sub_null_r (Vptr b Ptrofs.zero) m tg q $$ LIVE
  have FACT := live_trivial («Σ» := «Σ») b m tg q Ptrofs.zero Ptrofs.zero
  rw [ZERO] at FACT
  ihave %FACTS := FACT $$ LIVE
  ipure_intro
  refine ⟨FACTS.1, ?_⟩
  simp only [weak_valid, Ptrofs.unsigned_zero]
  exact le_of_lt (m.SZPOS (by rw [FACTS.1]; intro h; cases h))
end
end ClightPlus.ClightMemoryView
