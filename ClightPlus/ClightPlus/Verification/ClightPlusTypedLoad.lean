module
public import ClightPlus.Verification.ClightPlusMemAccess
@[expose] public section
namespace ClightPlus.ClightTypedLoad
open CRIS itreeS Iris BI Iris.Std ClightStmtSim ClightMemAccess
open scoped itreeS.ITreeNotations
noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]

/-- A cell describes the bytes being read; it gives no ownership of a loaded pointee. -/
def cell (chunk : memory_chunk) (p v : val) : iProp «Σ» :=
  iprop(∃ l : layout, ∃ q bytes, ⌜readable l chunk bytes v⌝ ∗ owns l p q bytes)

theorem cell_is_ptr chunk p v : cell («Σ» := «Σ») chunk p v ⊢ iprop(⌜is_ptr_val p = true⌝) := by
  iintro CELL
  iunfold cell in CELL
  icases CELL with ⟨%l, %q, %bytes, _, OWN⟩
  iapply owns_is_ptr $$ OWN

theorem cell_of_encoded chunk p v m tg ql ofs qd (CHUNK : chunk ≠ Many64)
    (ALIGN : size_chunk chunk ∣ Ptrofs.unsigned ofs)
    (DECODE : decode_val chunk (encode_val chunk v) = v) :
    (iprop(is_alive m tg ql (Val.subl p (Vptrofs ofs)) ∗
      points_to p m (encode_val chunk v) qd) : iProp «Σ») ⊢ cell chunk p v := by
  iintro OWN
  iunfold cell, owns
  iexists (layout.mk m tg ql ofs), qd, (encode_val chunk v)
  isplitl []
  · ipure_intro; exact readable_encoded _ _ _ CHUNK ALIGN DECODE
  · iexact OWN

theorem cell_of_live_pointer p v m tg ql ofs qd mv tgv qv
    (ALIGN : size_chunk Mptr ∣ Ptrofs.unsigned ofs) :
    (iprop(is_alive m tg ql (Val.subl p (Vptrofs ofs)) ∗
      points_to p m (encode_val Mptr v) qd ∗ is_alive mv tgv qv v) : iProp «Σ») ⊢
    iprop(cell Mptr p v ∗ is_alive mv tgv qv v) := by
  iintro ⟨LIVE, POINTS, POINTEE⟩
  ihave %DECODE := decode_encode_ptr_live v mv tgv qv $$ POINTEE
  isplitl [LIVE POINTS]
  · iapply cell_of_encoded (CHUNK := by simp [Mptr, Archi.ptr64])
      (ALIGN := ALIGN) (DECODE := DECODE)
    iframe
  · iexact POINTEE

theorem owns_cell l chunk p q bytes v (READ : readable l chunk bytes v) :
    owns («Σ» := «Σ») l p q bytes ⊢ cell chunk p v := by
  iintro CELL
  iunfold cell
  iexists l, q, bytes
  isplitl []
  · ipure_intro; exact READ
  · iexact CELL

variable {Γ : HRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]


variable [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)

theorem wsim_load sp chunk p v (RR : retr_type «Σ» val val) ps pt
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»))) :
    iprop(cell chunk p v ∗ Ist ∗ (cell chunk p v ∗ Ist -∗ RR v v)) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g val val RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_true (FailureMode.ccall .N MemName.load (chunk, p)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_true (FailureMode.ccall .U MemName.load (chunk, p))) := by
  iintro ⟨CELL, IST, POST⟩
  iunfold cell in CELL
  icases CELL with ⟨%l, %q, %bytes, %READ, OWN⟩
  iapply wsim_load_at_allowed (l := l) (q := q) (bytes := bytes) (v := v)
    (IMG := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
    (CALL_S := fun _ => rfl) (CALL_T := fun _ => rfl) (READ := READ) (SPEC := SPEC)
  isplitl [OWN]
  · iexact OWN
  · isplitl [IST]
    · iexact IST
    · iintro ⟨OWN, IST⟩
      iapply POST
      isplitl [OWN]
      · iunfold cell
        iexists l, q, bytes
        isplitl []
        · ipure_intro; exact READ
        · iexact OWN
      · iexact IST
theorem wsim_set_load sp chunk p v
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t id ptr ptr_ty ty k_s k_t e_s e_t ls lt
    (TEMP_S : alist_find ptr ls = some p) (TEMP_T : alist_find ptr lt = some p)
    (ACCESS : Ctypes.access_mode ty = Ctypes.By_value chunk)
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(cell chunk p v ∗ Ist ∗ (cell chunk p v ∗ Ist -∗
      wsim (Γ := Γ) (β := β) fl_s fl_t Ist (∅, ∅) g _ _ RR true true
        (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_true
          (ClightStmt.run genv ce publics fn_s .N (Clight.Sskip, k_s, e_s, alist_add id v ls))) ks)
        (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_true
          (ClightStmt.run genv ce publics fn_t .U (Clight.Sskip, k_t, e_t, alist_add id v lt))) kt))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_true (ClightStmt.run genv ce publics fn_s .N
        (Clight.Sset id (Clight.Ederef (Clight.Etempvar ptr ptr_ty) ty), k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_true (ClightStmt.run genv ce publics fn_t .U
        (Clight.Sset id (Clight.Ederef (Clight.Etempvar ptr ptr_ty) ty), k_t, e_t, lt))) kt) := by
  iintro ⟨CELL, IST, CONT⟩
  iunfold cell in CELL
  icases CELL with ⟨%l, %q, %bytes, %READ, OWN⟩
  iapply ClightMemAccess.wsim_set_load_allowed
    (IMG := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
    (CALL_S := fun _ => rfl) (CALL_T := fun _ => rfl) (SPEC := SPEC)
    (READ := READ) (TEMP_S := TEMP_S) (TEMP_T := TEMP_T) (ACCESS := ACCESS)
  isplitl [OWN]
  · iexact OWN
  · isplitl [IST]
    · iexact IST
    · iintro ⟨OWN, IST⟩
      iapply CONT
      isplitl [OWN]
      · iapply owns_cell (READ := READ) $$ OWN
      · iexact IST

end
end ClightPlus.ClightTypedLoad
