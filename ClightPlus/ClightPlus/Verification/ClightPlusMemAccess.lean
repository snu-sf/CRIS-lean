module
public import ClightPlus.Verification.ClightPlusExternalCall
public import ClightPlus.Verification.ClightPlusMemoryView
@[expose] public section
namespace ClightPlus.ClightMemAccess
open CRIS itreeS Iris BI Iris.Std ClightStmtSim Clight Ctypes
open scoped itreeS.ITreeNotations
noncomputable section

structure layout where
  allocation : metadata
  allocation_tag : tag
  live_fraction : Iris.Std.Qp
  offset : ptrofs

variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]

def owns (l : layout) (p : val) (q : Iris.Std.Qp) (bytes : List memval) : iProp «Σ» :=
  iprop(is_alive l.allocation l.allocation_tag l.live_fraction (Val.subl p (Vptrofs l.offset)) ∗
    points_to p l.allocation bytes q)

def readable (l : layout) (chunk : memory_chunk) (bytes : List memval) (v : val) : Prop :=
  bytes.length = size_chunk_nat chunk ∧ Mem.change_check chunk bytes = false ∧ chunk ≠ Many64 ∧
    size_chunk chunk ∣ Ptrofs.unsigned l.offset ∧ decode_val chunk bytes = v

theorem owns_is_ptr l p q bytes : owns («Σ» := «Σ») l p q bytes ⊢ iprop(⌜is_ptr_val p = true⌝) := by
  unfold owns
  iintro ⟨_, POINTS⟩
  iapply points_to_is_ptr $$ POINTS

theorem owns_zero m tg ql p q bytes :
    owns («Σ» := «Σ») ⟨m, tg, ql, Ptrofs.zero⟩ p q bytes ⊣⊢
      iprop(is_alive m tg ql p ∗ points_to p m bytes q) := by
  unfold owns
  constructor
  · iintro ⟨LIVE, POINTS⟩
    ihave %ZERO := points_to_sub_null_r p m bytes q $$ POINTS
    ieval (rewrite [ZERO]) in LIVE
    iframe
  · iintro ⟨LIVE, POINTS⟩
    ihave %ZERO := points_to_sub_null_r p m bytes q $$ POINTS
    simp only [ZERO]
    iframe

theorem readable_encoded l chunk v (CHUNK : chunk ≠ Many64)
    (ALIGN : size_chunk chunk ∣ Ptrofs.unsigned l.offset)
    (DECODE : decode_val chunk (encode_val chunk v) = v) :
    readable l chunk (encode_val chunk v) v :=
  ⟨encode_val_length _ _, Mem.encode_val_change_check_false _ _, CHUNK, ALIGN, DECODE⟩
variable {Γ : HRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]


variable [stateGS «Σ»]
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable (Ep : CoPset × CoPset) (g : isim_rel.{0,0,0} «Σ»)
local notation "sim" => wsim (Γ := Γ) (β := β) fl_s fl_t Ist

theorem wsim_load_at_allowed sp msk_s msk_t l chunk p q bytes v
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (READ : readable l chunk bytes v)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» val val) ps pt :
    iprop(owns l p q bytes ∗ Ist ∗ (owns l p q bytes ∗ Ist -∗ RR v v)) ⊢
    sim Ep g val val RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (FailureMode.ccall .N MemName.load (chunk, p)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (FailureMode.ccall .U MemName.load (chunk, p))) := by
  rcases READ with ⟨LEN, CHANGE, CHUNK, ALIGN, DECODE⟩
  iintro ⟨CELL, IST, POST⟩
  iapply ClightExternalCall.wsim_ccall (x :=
    (chunk, p, l.allocation, l.allocation_tag, l.live_fraction, l.offset, q, bytes))
    (Q := fun v' => iprop(⌜v' = v⌝ ∗ owns l p q bytes))
    (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (SPEC := SPEC)
  · intro ret
    iintro ⟨%loaded, %FACTS, LIVE, POINTS⟩
    rcases FACTS with ⟨EQ, VAL⟩
    iexists loaded
    isplitl []
    · ipure_intro; exact EQ
    · isplitl []
      · ipure_intro; exact VAL.symm.trans DECODE
      · iunfold owns
        iframe
  · isplitl [CELL]
    · isplitl []
      · ipure_intro; exact ⟨rfl, LEN, CHANGE, CHUNK, ALIGN⟩
      · iunfold owns in CELL; iexact CELL
    · isplitl [IST]
      · iexact IST
      · iintro %loaded ⟨⟨%EQ, CELL⟩, IST⟩
        subst loaded
        iapply POST
        iframe

theorem wsim_store_at_allowed sp msk_s msk_t l chunk p bytes v
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.store))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.store))
    (LEN : bytes.length = size_chunk_nat chunk)
    (ALIGN : size_chunk chunk ∣ Ptrofs.unsigned l.offset)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.store)) =
      fsp_some (MemA.store_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» Unit Unit) ps pt :
    iprop(owns l p 1 bytes ∗ Ist ∗
      (owns l p 1 (encode_val chunk v) ∗ Ist -∗ RR () ())) ⊢
    sim Ep g Unit Unit RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (FailureMode.ccall .N MemName.store (chunk, p, v)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (FailureMode.ccall .U MemName.store (chunk, p, v))) := by
  iintro ⟨CELL, IST, POST⟩
  iapply ClightExternalCall.wsim_ccall
    (x := (chunk, p, l.allocation, l.offset, l.allocation_tag, l.live_fraction, v))
    (Q := fun _ => owns l p 1 (encode_val chunk v))
    (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (SPEC := SPEC)
  · intro ret
    iintro ⟨%bytes', %FACTS, LIVE, POINTS⟩
    rcases FACTS with ⟨EQ, rfl⟩
    iexists ()
    isplitl []
    · ipure_intro; exact EQ
    · iunfold owns
      iframe
  · isplitl [CELL]
    · iexists bytes
      isplitl []
      · ipure_intro; exact ⟨rfl, LEN, ALIGN⟩
      · iunfold owns in CELL; iexact CELL
    · isplitl [IST]
      · iexact IST
      · iintro %u ⟨CELL, IST⟩
        cases u
        iapply POST
        iframe

theorem wsim_set_load_allowed sp msk_s msk_t l chunk p q bytes v
    (IMG : img_msk msk_s)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (READ : readable l chunk bytes v)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t id ptr ptr_ty ty k_s k_t e_s e_t ls lt
    (TEMP_S : alist_find ptr ls = some p) (TEMP_T : alist_find ptr lt = some p)
    (ACCESS : Ctypes.access_mode ty = Ctypes.By_value chunk)
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(owns l p q bytes ∗ Ist ∗ (owns l p q bytes ∗ Ist -∗
      sim (∅, ∅) g _ _ RR true true
        (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
          (ClightStmt.run genv ce publics fn_s .N (Clight.Sskip, k_s, e_s, alist_add id v ls))) ks)
        (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
          (ClightStmt.run genv ce publics fn_t .U (Clight.Sskip, k_t, e_t, alist_add id v lt))) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (ClightStmt.run genv ce publics fn_s .N
        (Clight.Sset id (Clight.Ederef (Clight.Etempvar ptr ptr_ty) ty), k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (ClightStmt.run genv ce publics fn_t .U
        (Clight.Sset id (Clight.Ederef (Clight.Etempvar ptr ptr_ty) ty), k_t, e_t, lt))) kt) := by
  iintro ⟨CELL, IST, CONT⟩
  ihave %PTR := owns_is_ptr l p q bytes $$ CELL
  iapply ClightStmtSim.wsim_set_load
    (QQ := fun vs vt => iprop(⌜vs = v ∧ vt = v⌝ ∗ owns l p q bytes ∗ Ist))
    (TEMP_S := TEMP_S) (TEMP_T := TEMP_T) (PTR_S := PTR) (PTR_T := PTR)
    (ACCESS_S := ACCESS) (ACCESS_T := ACCESS)
  isplitl [CELL IST]
  · iapply wsim_load_at_allowed (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T)
      (READ := READ) (SPEC := SPEC)
    isplitl [CELL]
    · iexact CELL
    · isplitl [IST]
      · iexact IST
      · iintro POST
        isplitl []
        · ipure_intro; exact ⟨rfl, rfl⟩
        · iexact POST
  · iintro %vs %vt ⟨%EQ, CELL, IST⟩
    rcases EQ with ⟨rfl, rfl⟩
    iapply CONT
    iframe

theorem wsim_assign_load_allowed sp msk_s msk_t lr cr pr qr br v lw cw pw bw stored
    (IMG : img_msk msk_s)
    (LOAD_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (LOAD_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (STORE_S : ClightCall.allowed msk_s (fn_name MemName.store))
    (STORE_T : ClightCall.allowed msk_t (fn_name MemName.store))
    (READ : readable lr cr br v) (LEN : bw.length = size_chunk_nat cw)
    (ALIGN : size_chunk cw ∣ Ptrofs.unsigned lw.offset)
    (LOAD_SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    (STORE_SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.store)) =
      fsp_some (MemA.store_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t lhs ptr ptr_ty ty k_s k_t e_s e_t ls lt
    (TEMP_S : alist_find ptr ls = some pr) (TEMP_T : alist_find ptr lt = some pr)
    (LHS_S : eval_lvalue_c_mode (eff := crisE «Σ») genv ce e_s ls .N lhs = Ret pw)
    (LHS_T : eval_lvalue_c_mode (eff := crisE «Σ») genv ce e_t lt .U lhs = Ret pw)
    (ACCESS_R : access_mode ty = By_value cr)
    (ACCESS_W : access_mode (typeof lhs) = By_value cw)
    (CAST_S : sem_cast_c_mode (eff := crisE «Σ») .N v ty (typeof lhs) = Ret stored)
    (CAST_T : sem_cast_c_mode (eff := crisE «Σ») .U v ty (typeof lhs) = Ret stored)
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(owns lr pr qr br ∗ owns lw pw 1 bw ∗ Ist ∗
      (owns lr pr qr br ∗ owns lw pw 1 (encode_val cw stored) ∗ Ist -∗
        sim (∅, ∅) g _ _ RR true true
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
            (ClightStmt.run genv ce publics fn_s .N (Sskip, k_s, e_s, ls))) ks)
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
            (ClightStmt.run genv ce publics fn_t .U (Sskip, k_t, e_t, lt))) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (ClightStmt.run genv ce publics fn_s .N
        (Sassign lhs (Ederef (Etempvar ptr ptr_ty) ty), k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (ClightStmt.run genv ce publics fn_t .U
        (Sassign lhs (Ederef (Etempvar ptr ptr_ty) ty), k_t, e_t, lt))) kt) := by
  iintro ⟨SRC, DST, IST, CONT⟩
  ihave %PTR := owns_is_ptr lr pr qr br $$ SRC
  rw [ClightStmt.run_assign, ClightStmt.run_assign, LHS_S, LHS_T]
  simp only [bind_ret_l]
  rw [ClightStmt.eval_load_temp genv ce .N ptr ptr_ty ty cr pr e_s ls TEMP_S PTR ACCESS_R,
    ClightStmt.eval_load_temp genv ce .U ptr ptr_ty ty cr pr e_t lt TEMP_T PTR ACCESS_R]
  simp only [exec_bind, bind_bind]
  iapply wsim_bind (QQ := fun vs vt => iprop(⌜vs = v ∧ vt = v⌝ ∗ owns lr pr qr br ∗ Ist))
  isplitl [SRC IST]
  · iapply wsim_load_at_allowed (IMG := IMG) (CALL_S := LOAD_S) (CALL_T := LOAD_T)
      (READ := READ) (SPEC := LOAD_SPEC)
    isplitl [SRC]
    · iexact SRC
    · isplitl [IST]
      · iexact IST
      · iintro POST
        isplitl []
        · ipure_intro; exact ⟨rfl, rfl⟩
        · iexact POST
  · iintro %vs %vt ⟨%EQ, SRC, IST⟩
    rcases EQ with ⟨rfl, rfl⟩
    have TY : typeof (Ederef (Etempvar ptr ptr_ty) ty) = ty := rfl
    simp only [TY, CAST_S, CAST_T, exec_ret, bind_ret_l,
      assign_loc_c_mode, ACCESS_W]
    iapply wsim_bind (QQ := fun (_ _ : Unit) => iprop(owns lw pw 1 (encode_val cw stored) ∗ Ist))
    isplitl [DST IST]
    · iapply wsim_store_at_allowed (IMG := IMG) (CALL_S := STORE_S) (CALL_T := STORE_T)
        (LEN := LEN) (ALIGN := ALIGN) (SPEC := STORE_SPEC)
      isplitl [DST]
      · iexact DST
      · isplitl [IST]
        · iexact IST
        · iintro POST; iexact POST
    · iintro %u %w ⟨DST, IST⟩
      cases u; cases w
      simp only [exec_tau, bind_tau]
      iapply wsim_tau_src
      iapply wsim_tau_tgt
      iapply CONT
      iframe

theorem wsim_load_at sp msk_s msk_t l chunk p q bytes v
    (IMG : img_msk msk_s) (_IMG_T : img_msk msk_t)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (READ : readable l chunk bytes v)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» val val) ps pt :
    iprop(owns l p q bytes ∗ Ist ∗ (owns l p q bytes ∗ Ist -∗ RR v v)) ⊢
    sim Ep g val val RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (FailureMode.ccall .N MemName.load (chunk, p)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (FailureMode.ccall .U MemName.load (chunk, p))) := by
  iintro H
  iapply wsim_load_at_allowed (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (READ := READ) (SPEC := SPEC)
  iexact H

theorem wsim_store_at sp msk_s msk_t l chunk p bytes v
    (IMG : img_msk msk_s) (_IMG_T : img_msk msk_t)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.store))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.store))
    (LEN : bytes.length = size_chunk_nat chunk)
    (ALIGN : size_chunk chunk ∣ Ptrofs.unsigned l.offset)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.store)) =
      fsp_some (MemA.store_spec («Σ» := «Σ»)))
    (RR : retr_type «Σ» Unit Unit) ps pt :
    iprop(owns l p 1 bytes ∗ Ist ∗
      (owns l p 1 (encode_val chunk v) ∗ Ist -∗ RR () ())) ⊢
    sim Ep g Unit Unit RR ps pt
      (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (FailureMode.ccall .N MemName.store (chunk, p, v)))
      (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (FailureMode.ccall .U MemName.store (chunk, p, v))) := by
  iintro H
  iapply wsim_store_at_allowed (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (LEN := LEN) (ALIGN := ALIGN) (SPEC := SPEC)
  iexact H

theorem wsim_set_load sp msk_s msk_t l chunk p q bytes v
    (IMG : img_msk msk_s) (_IMG_T : img_msk msk_t)
    (CALL_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (CALL_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (READ : readable l chunk bytes v)
    (SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t id ptr ptr_ty ty k_s k_t e_s e_t ls lt
    (TEMP_S : alist_find ptr ls = some p) (TEMP_T : alist_find ptr lt = some p)
    (ACCESS : Ctypes.access_mode ty = Ctypes.By_value chunk)
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(owns l p q bytes ∗ Ist ∗ (owns l p q bytes ∗ Ist -∗
      sim (∅, ∅) g _ _ RR true true
        (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
          (ClightStmt.run genv ce publics fn_s .N (Clight.Sskip, k_s, e_s, alist_add id v ls))) ks)
        (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
          (ClightStmt.run genv ce publics fn_t .U (Clight.Sskip, k_t, e_t, alist_add id v lt))) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (ClightStmt.run genv ce publics fn_s .N
        (Clight.Sset id (Clight.Ederef (Clight.Etempvar ptr ptr_ty) ty), k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (ClightStmt.run genv ce publics fn_t .U
        (Clight.Sset id (Clight.Ederef (Clight.Etempvar ptr ptr_ty) ty), k_t, e_t, lt))) kt) := by
  iintro H
  iapply wsim_set_load_allowed (IMG := IMG) (CALL_S := CALL_S) (CALL_T := CALL_T) (READ := READ) (SPEC := SPEC) (TEMP_S := TEMP_S) (TEMP_T := TEMP_T) (ACCESS := ACCESS)
  iexact H

theorem wsim_assign_load sp msk_s msk_t lr cr pr qr br v lw cw pw bw stored
    (IMG : img_msk msk_s) (_IMG_T : img_msk msk_t)
    (LOAD_S : ClightCall.allowed msk_s (fn_name MemName.load))
    (LOAD_T : ClightCall.allowed msk_t (fn_name MemName.load))
    (STORE_S : ClightCall.allowed msk_s (fn_name MemName.store))
    (STORE_T : ClightCall.allowed msk_t (fn_name MemName.store))
    (READ : readable lr cr br v) (LEN : bw.length = size_chunk_nat cw)
    (ALIGN : size_chunk cw ∣ Ptrofs.unsigned lw.offset)
    (LOAD_SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.load)) =
      fsp_some (MemA.load_spec («Σ» := «Σ»)))
    (STORE_SPEC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.store)) =
      fsp_some (MemA.store_spec («Σ» := «Σ»)))
    genv ce publics fn_s fn_t lhs ptr ptr_ty ty k_s k_t e_s e_t ls lt
    (TEMP_S : alist_find ptr ls = some pr) (TEMP_T : alist_find ptr lt = some pr)
    (LHS_S : eval_lvalue_c_mode (eff := crisE «Σ») genv ce e_s ls .N lhs = Ret pw)
    (LHS_T : eval_lvalue_c_mode (eff := crisE «Σ») genv ce e_t lt .U lhs = Ret pw)
    (ACCESS_R : access_mode ty = By_value cr)
    (ACCESS_W : access_mode (typeof lhs) = By_value cw)
    (CAST_S : sem_cast_c_mode (eff := crisE «Σ») .N v ty (typeof lhs) = Ret stored)
    (CAST_T : sem_cast_c_mode (eff := crisE «Σ») .U v ty (typeof lhs) = Ret stored)
    {R_s R_t : Type} (RR : retr_type «Σ» R_s R_t) ps pt
    (ks : ClightStmt.result → itree (crisE «Σ») R_s)
    (kt : ClightStmt.result → itree (crisE «Σ») R_t) :
    iprop(owns lr pr qr br ∗ owns lw pw 1 bw ∗ Ist ∗
      (owns lr pr qr br ∗ owns lw pw 1 (encode_val cw stored) ∗ Ist -∗
        sim (∅, ∅) g _ _ RR true true
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s
            (ClightStmt.run genv ce publics fn_s .N (Sskip, k_s, e_s, ls))) ks)
          (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t
            (ClightStmt.run genv ce publics fn_t .U (Sskip, k_t, e_t, lt))) kt))) ⊢
    sim Ep g _ _ RR ps pt
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) sp msk_s (ClightStmt.run genv ce publics fn_s .N
        (Sassign lhs (Ederef (Etempvar ptr ptr_ty) ty), k_s, e_s, ls))) ks)
      (ITree.bind (exec (Γ := Γ) (β := β) (τ := τ) ∅ msk_t (ClightStmt.run genv ce publics fn_t .U
        (Sassign lhs (Ederef (Etempvar ptr ptr_ty) ty), k_t, e_t, lt))) kt) := by
  iintro H
  iapply wsim_assign_load_allowed (IMG := IMG) (LOAD_S := LOAD_S) (LOAD_T := LOAD_T) (STORE_S := STORE_S) (STORE_T := STORE_T) (READ := READ) (LEN := LEN) (ALIGN := ALIGN) (LOAD_SPEC := LOAD_SPEC) (STORE_SPEC := STORE_SPEC) (TEMP_S := TEMP_S) (TEMP_T := TEMP_T) (LHS_S := LHS_S) (LHS_T := LHS_T) (ACCESS_R := ACCESS_R) (ACCESS_W := ACCESS_W) (CAST_S := CAST_S) (CAST_T := CAST_T)
  iexact H

end
end ClightPlus.ClightMemAccess
