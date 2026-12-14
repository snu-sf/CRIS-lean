module
public import ClightPlus.Verification.ClightPlusFunction
public import ClightPlus.Verification.ClightPlusMemAccess
@[expose] public section
namespace ClightPlus.ClightFunctionSim
open CRIS itreeS Clight Ctypes Cop Clightdefs Iris BI Iris.Std ClightStmtSim
open scoped itreeS.ITreeNotations
noncomputable section
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ] [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)

variable [clightmemGS «Σ»]
variable (g : isim_rel.{0,0,0} «Σ»)
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

def local_cell (m : metadata) (b : block) (size : _root_.Int) (bytes : List memval) : iProp «Σ» :=
  iprop(⌜m.blk = some b ∧ m.sz = size ∧ (bytes.length : _root_.Int) = size⌝ ∗
    is_alive m Local 1 (Vptr b Ptrofs.zero) ∗ points_to (Vptr b Ptrofs.zero) m bytes 1)

theorem salloc Ep sp msk_s msk_t size
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.salloc))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.salloc))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.salloc)) =
      fsp_some (MemA.salloc_spec («Σ» := «Σ»)))
    (SIZE : 0 < size ∧ size ≤ Ptrofs.max_unsigned)
    (RR : retr_type «Σ» block block) ps pt :
    iprop(Ist ∗ (∀ m b, local_cell m b size (List.replicate size.toNat memval.Undef) ∗ Ist -∗
      RR b b)) ⊢ sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (FailureMode.ccall .N MemName.salloc size))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (FailureMode.ccall .U MemName.salloc size)) := by
  iintro ⟨IST, POST⟩
  iapply ClightExternalCall.wsim_ccall (x := size)
    (Q := fun b => iprop(∃ m, local_cell m b size (List.replicate size.toNat memval.Undef)))
    (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (SPEC := SPEC)
  · intro ret
    iintro ⟨%m, %addr, %b, %FACTS, POINTS, LIVE⟩
    rcases FACTS with ⟨EQ, BLK, SZ⟩
    ihave ⟨LIVE, EQPTR⟩ := live_trivial_offset m addr Local 1 b BLK $$ LIVE
    ihave MOVE := equiv_point_comm addr (Vptr b Ptrofs.zero) 1 m _ $$ EQPTR
    ihave POINTS := MOVE $$ POINTS
    iexists b
    isplitl []
    · ipure_intro; exact EQ
    · iexists m
      iunfold local_cell
      isplitl []
      · ipure_intro
        exact ⟨BLK, SZ, by simp only [List.length_replicate]; omega⟩
      · iframe
  · isplitl []
    · ipure_intro; exact ⟨rfl, SIZE⟩
    · isplitl [IST]
      · iexact IST
      · iintro %b ⟨⟨%m, CELL⟩, IST⟩
        iapply POST
        iframe

def allocated (ce : cp_cenv) (e : cp_env) : List (ident × Ctypes.type) → cp_env → iProp «Σ»
  | [], e' => iprop(⌜e' = e⌝)
  | (id, ty) :: vars, e' => iprop(∃ m b,
      local_cell m b (sizeof ce ty) (List.replicate (sizeof ce ty).toNat memval.Undef) ∗
      allocated ce (alist_add id (b, ty) e) vars e')

theorem allocate Ep sp msk_s msk_t ce e vars
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.salloc))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.salloc))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.salloc)) =
      fsp_some (MemA.salloc_spec («Σ» := «Σ»)))
    (SIZES : ∀ id ty, (id, ty) ∈ vars → 0 < sizeof ce ty ∧ sizeof ce ty ≤ Ptrofs.max_unsigned)
    (RR : retr_type «Σ» cp_env cp_env) ps pt :
    iprop(Ist ∗ (∀ e', allocated ce e vars e' ∗ Ist -∗ RR e' e')) ⊢
    sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (alloc_variables_c_mode .N ce e vars))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (alloc_variables_c_mode .U ce e vars)) := by
  induction vars generalizing Ep e RR ps pt with
  | nil =>
      simp only [alloc_variables_c_mode, exec_ret]
      iintro ⟨IST, POST⟩
      iapply wsim_ret
      iapply POST
      isplitl []
      · iunfold allocated; ipure_intro; rfl
      · iexact IST
  | cons hd vars IH =>
      rcases hd with ⟨id, ty⟩
      iintro ⟨IST, POST⟩
      simp only [alloc_variables_c_mode, exec_bind]
      iapply wsim_bind (QQ := fun b b' => iprop(⌜b' = b⌝ ∗ ∃ m,
        local_cell m b (sizeof ce ty) (List.replicate (sizeof ce ty).toNat memval.Undef) ∗ Ist))
      isplitl [IST]
      · iapply salloc (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (SPEC := SPEC)
          (SIZE := SIZES id ty (by simp))
        isplitl [IST]
        · iexact IST
        · iintro %m %b ⟨CELL, IST⟩
          isplitl []
          · ipure_intro; rfl
          · iexists m; iframe
      · iintro %b %b' ⟨%EQ, %m, CELL, IST⟩
        subst b'
        iapply IH (SIZES := fun id ty IN => SIZES id ty (List.mem_cons_of_mem _ IN))
        isplitl [IST]
        · iexact IST
        · iintro %e' ⟨TAIL, IST⟩
          iapply POST
          isplitl [CELL TAIL]
          · iunfold allocated; iexists m, b; iframe
          · iexact IST

theorem sfree Ep sp msk_s msk_t m b size bytes
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.sfree))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.sfree))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.sfree)) =
      fsp_some (MemA.sfree_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» Unit Unit) ps pt :
    iprop(local_cell m b size bytes ∗ Ist ∗ (Ist -∗ RR () ())) ⊢
    sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (FailureMode.ccall .N MemName.sfree (some b, size)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (FailureMode.ccall .U MemName.sfree (some b, size))) := by
  iintro ⟨CELL, IST, POST⟩
  iunfold local_cell in CELL
  icases CELL with ⟨%FACTS, LIVE, POINTS⟩
  rcases FACTS with ⟨BLK, SZ, LEN⟩
  iapply ClightExternalCall.wsim_ccall (x := ()) (Q := fun _ => iprop(True))
    (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (SPEC := SPEC)
  · intro ret
    iintro %EQ
    iexists ()
    isplitl []
    · ipure_intro; exact EQ
    · ipure_intro; trivial
  · isplitl [LIVE POINTS]
    · iexists m, bytes, (Vptr b Ptrofs.zero)
      isplitl []
      · ipure_intro; exact ⟨by rw [BLK, SZ], LEN.trans SZ.symm⟩
      · iframe
    · isplitl [IST]
      · iexact IST
      · iintro %u ⟨_, IST⟩
        cases u
        iapply POST $$ IST

def locals (bs : List (block × _root_.Int)) : iProp «Σ» :=
  iprop([∗list] bs0 ∈ bs, ∃ m bytes, local_cell m bs0.1 bs0.2 bytes)

theorem cleanup Ep sp msk_s msk_t bs
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.sfree))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.sfree))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.sfree)) =
      fsp_some (MemA.sfree_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» Unit Unit) ps pt :
    iprop(locals bs ∗ Ist ∗ (Ist -∗ RR () ())) ⊢ sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (free_list_aux_mode .N bs))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (free_list_aux_mode .U bs)) := by
  induction bs generalizing Ep ps pt with
  | nil =>
      simp only [free_list_aux_mode, exec_ret]
      iintro ⟨_, IST, POST⟩
      iapply wsim_ret
      iapply POST $$ IST
  | cons hd bs IH =>
      rcases hd with ⟨b, size⟩
      iintro ⟨LOCALS, IST, POST⟩
      iunfold locals in LOCALS
      icases LOCALS with ⟨⟨%m, %bytes, HEAD⟩, TAIL⟩
      simp only [free_list_aux_mode, exec_bind]
      iapply wsim_bind (QQ := fun (_ _ : Unit) => Ist)
      isplitl [HEAD IST]
      · iapply sfree (m := m) (bytes := bytes) (IMG := IMG)
          (CALL_S := CALL_S) (CALL_T := CALL_T) (SPEC := SPEC)
        isplitl [HEAD]
        · iexact HEAD
        · isplitl [IST]
          · iexact IST
          · iintro IST; iexact IST
      · iintro %u %v IST
        cases u; cases v
        iapply IH
        iframe
        iunfold locals
        iexact TAIL

theorem finish Ep sp msk_s msk_t ce e le_s le_t v
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.sfree))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.sfree))
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.sfree)) =
      fsp_some (MemA.sfree_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» val val) ps pt :
    iprop(locals (blocks_of_env ce (PTree.elements (PTree_Properties.of_list e))) ∗
      Ist ∗ (Ist -∗ RR v v)) ⊢ sim Ep g _ _ RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
        (ClightFunction.finish ce .N e (none, le_s, v)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
        (ClightFunction.finish ce .U e (none, le_t, v))) := by
  iintro ⟨LOCALS, IST, POST⟩
  simp only [ClightFunction.finish_return, exec_bind]
  iapply wsim_bind (QQ := fun (_ _ : Unit) => Ist)
  isplitl [LOCALS IST]
  · iapply cleanup (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (SPEC := SPEC)
    isplitl [LOCALS]
    · iexact LOCALS
    · isplitl [IST]
      · iexact IST
      · iintro IST; iexact IST
  · iintro %u %w IST
    simp only [exec_ret]
    iapply wsim_ret
    iapply POST $$ IST

end
end ClightPlus.ClightFunctionSim
