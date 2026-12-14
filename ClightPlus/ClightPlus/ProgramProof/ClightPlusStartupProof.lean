module
public import ClightPlus.ProgramProof.ClightPlusStartupSpec
public import ClightPlus.ProofMode.ClightPlusMemTactics
public import ClightPlus.Mem.ClightPlusMemN
@[expose] public section
namespace ClightPlus.StartupProof
open CRIS itreeS Iris BI Iris.Std Iris.ProofMode
open StartupSpec

theorem argc_signed (args : Startup.arguments) (VALID : Startup.valid_input args) :
    Int.signed (Int.repr (Startup.argc args)) = Startup.argc args := by
  apply Int.signed_repr
  have LO := VALID.1.1
  have HI := VALID.1.2
  constructor
  · exact le_trans (by decide : Int.min_signed ≤ 0) LO
  · exact HI

theorem chunk_unsigned (chunk : memory_chunk) :
    Ptrofs.unsigned (Ptrofs.repr (size_chunk chunk)) = size_chunk chunk := by
  apply Ptrofs.unsigned_repr
  cases chunk <;> simp [size_chunk, Ptrofs.max_unsigned, wordMaxUnsigned,
    Ptrofs.wordsize, Archi.ptr64, wordModulus]

theorem offset_next (chunk : memory_chunk) (offset : _root_.Int)
    (BOUND : 0 ≤ offset ∧ offset ≤ Ptrofs.max_unsigned) :
    Ptrofs.add (Ptrofs.repr offset) (Ptrofs.repr (size_chunk chunk)) =
      Ptrofs.repr (offset + size_chunk chunk) := by
  rw [Ptrofs.add_unsigned, chunk_unsigned, Ptrofs.unsigned_repr offset BOUND]

theorem string_size_repr (bytes : List Byte.int) (VALID : Startup.valid_string bytes) :
    Ptrofs.unsigned (Ptrofs.repr (Startup.string_size bytes)) = Startup.string_size bytes := by
  apply Ptrofs.unsigned_repr
  exact ⟨le_of_lt VALID.2.1, VALID.2.2⟩

theorem array_size_repr (args : Startup.arguments) (VALID : Startup.valid_input args) :
    Ptrofs.unsigned (Ptrofs.repr (Startup.array_size args)) = Startup.array_size args := by
  apply Ptrofs.unsigned_repr
  exact ⟨le_of_lt VALID.2.2.1, VALID.2.2.2⟩

theorem encoded_length (chunk : memory_chunk) (values : List val) :
    ((encoded chunk values).length : _root_.Int) = values.length * size_chunk chunk := by
  induction values with
  | nil => simp [encoded]
  | cons v values IH =>
    change (((encode_val chunk v ++ encoded chunk values).length : Nat) : _root_.Int) = _
    simp only [List.length_append, Nat.cast_add, encode_val_length, IH, List.length_cons,
      Nat.cast_add, Nat.cast_one, size_chunk_conv]
    simp [add_mul, add_comm]

theorem encoded_append (chunk : memory_chunk) (xs ys : List val) :
    encoded chunk (xs ++ ys) = encoded chunk xs ++ encoded chunk ys := by
  simp [encoded]

theorem string_contents_length (bytes : List Byte.int) :
    ((string_contents bytes).length : _root_.Int) = Startup.string_size bytes := by
  unfold string_contents
  rw [encoded_length]
  simp [Startup.string_size, size_chunk]

theorem empty_valid_string : Startup.valid_string [] := by
  simp [Startup.valid_string, Startup.string_size, Ptrofs.max_unsigned,
    wordMaxUnsigned, wordModulus, Ptrofs.wordsize, Archi.ptr64]

theorem empty_valid_input : Startup.valid_input [] := by
  simp [Startup.valid_input, Startup.argc, Startup.array_size, size_chunk, Mptr,
    Ptrofs.max_unsigned, wordMaxUnsigned, wordModulus, Ptrofs.wordsize, Archi.ptr64,
    Int.max_signed, wordMaxSigned, wordHalfModulus]


open scoped itreeS.ITreeNotations
set_option maxHeartbeats 4000000
noncomputable section
universe rs rt
variable {Γ : HRA.{1}} {«Σ» : GRA.{1}} {α : GAT.t.{1}}
variable {β : GATIntp.t (iProp «Σ») α} {τ : TypG.t.{1}}
variable [subHG Γ «Σ»] [invGS Γ «Σ» α] [crisG Γ «Σ» α β τ]
variable [stateGS «Σ»] [clightmemGS «Σ»]
variable (sp : specmap.{0} «Σ») (genv : GEnv.t.{0})
variable (MEMORY : MemN.sp genv ⊆ sp)
variable (fl_s fl_t : GMap fname (Option (fbody.{0} «Σ»))) (Ist : iProp «Σ»)
variable {R_s : Type rs} {R_t : Type rt} (Ep : CoPset × CoPset)
variable (g : isim_rel.{0,rs,rt} «Σ») (RR : retr_type.{0,rs,rt} «Σ» R_s R_t)

def src {R : Type rs} (t : itree (crisE.{0} «Σ») R) :=
  SB.sandbox (msk_scp [] msk_true) (SModTr.trans (Γ := Γ) (β := β) sp t)
def tgt {R : Type rt} (t : itree (crisE.{0} «Σ») R) :=
  SB.sandbox (msk_real (msk_scp [] msk_true))
    (SModTr.trans (Γ := Γ) (β := β) (∅ : specmap «Σ») t)

theorem src_bind {X : Type rs} {Y : Type rt} (t : itree (crisE.{0} «Σ») X)
    (k : X → itree (crisE.{0} «Σ») Y) :
    src (Γ := Γ) (β := β) (τ := τ) sp (ITree.bind t k) =
      ITree.bind (src (Γ := Γ) (β := β) (τ := τ) sp t)
        (fun x => src (Γ := Γ) (β := β) (τ := τ) sp (k x)) := by
  simp only [src, SRed.bind, SBRed.bind]

theorem tgt_bind {X : Type rs} {Y : Type rt} (t : itree (crisE.{0} «Σ») X)
    (k : X → itree (crisE.{0} «Σ») Y) :
    tgt (Γ := Γ) (β := β) (τ := τ) (ITree.bind t k) =
      ITree.bind (tgt (Γ := Γ) (β := β) (τ := τ) t)
        (fun x => tgt (Γ := Γ) (β := β) (τ := τ) (k x)) := by
  simp only [tgt, SRed.bind, SBRed.bind]

theorem src_ret {X : Type rs} (x : X) :
    src (Γ := Γ) (β := β) (τ := τ) sp (Ret x) = Ret x := by
  simp only [src, SRed.ret, SBRed.ret]

theorem tgt_ret {X : Type rs} (x : X) :
    tgt (Γ := Γ) (β := β) (τ := τ) (Ret x) = Ret x := by
  simp only [tgt, SRed.ret, SBRed.ret]

include MEMORY in
theorem store_values_rule (chunk : memory_chunk) (b : block) (m : metadata)
    (offset : _root_.Int) (values : List val)
    (BOUND : 0 ≤ offset ∧ offset + values.length * size_chunk chunk ≤ Ptrofs.max_unsigned)
    (ALIGN : size_chunk chunk ∣ offset)
    (ks : Unit → itree (crisE.{0} «Σ») R_s) (kt : Unit → itree (crisE.{0} «Σ») R_t) :
    iprop((Vptr b (Ptrofs.repr offset) ↦[m, (1 : Iris.Std.Qp)]
        List.replicate (values.length * size_chunk_nat chunk) memval.Undef) ∗
      (live[m, Local, (1 : Iris.Std.Qp)] (Vptr b Ptrofs.zero)) ∗ Ist ∗
      ((Vptr b (Ptrofs.repr offset) ↦[m, (1 : Iris.Std.Qp)] encoded chunk values) ∗
        (live[m, Local, (1 : Iris.Std.Qp)] (Vptr b Ptrofs.zero)) ∗ Ist -∗
        wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true (ks ()) (kt ()))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
      (ITree.bind (src (Γ := Γ) (β := β) (τ := τ) sp (Startup.store_values .N chunk b offset values)) ks)
      (ITree.bind (tgt (Γ := Γ) (β := β) (τ := τ) (Startup.store_values .U chunk b offset values)) kt) := by
  induction values generalizing offset with
  | nil =>
    iintro ⟨POINTS, LIVE, IST, CONT⟩
    simp only [Startup.store_values, src, tgt]
    cNormS; cNormT
    iapply CONT
    simp only [List.length_nil, Nat.zero_mul, List.replicate_zero, encoded,
      List.map_nil, List.flatten_nil]
    iframe
  | cons v values IH =>
    have CHUNK := size_chunk_pos chunk
    have OFFSET : 0 ≤ offset ∧ offset ≤ Ptrofs.max_unsigned := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at BOUND
      constructor
      · exact BOUND.1
      · have : 0 ≤ (values.length : _root_.Int) := by omega
        have := _root_.Int.mul_nonneg (by omega : 0 ≤ (values.length : _root_.Int) + 1) (le_of_lt CHUNK)
        omega
    iintro ⟨POINTS, LIVE, IST, CONT⟩
    have REPL : List.replicate ((v :: values).length * size_chunk_nat chunk) memval.Undef =
        List.replicate (size_chunk_nat chunk) memval.Undef ++
        List.replicate (values.length * size_chunk_nat chunk) memval.Undef := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm, List.replicate_add]
    rw [REPL]
    ihave ⟨HEAD, TAIL⟩ := points_to_split (Vptr b (Ptrofs.repr offset)) _ _ m 1 $$ POINTS
    simp only [Startup.store_values, src, tgt, FailureMode.ccall]
    cStepsS; cStepsT
    try iapply wsim_tau_src
    try iapply wsim_tau_tgt
    have STORE : PartialMap.get? sp.1 (fname.funid (fn_name MemName.store)) =
        fsp_some (MemA.store_spec («Σ» := «Σ»)) := by
      apply MEMORY.1
      simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
        MemName.init_mem, MemName.salloc, MemName.sfree, MemName.load, MemName.store,
        lookup_insert_ne, lookup_insert]
    rw [STORE]
    try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
      (fname.funid (fn_name MemName.store)) = none from lookup_empty)]
    cNormS; cNormT
    cMemStore (chunk, Vptr b (Ptrofs.repr offset), m, Ptrofs.repr offset,
      Local, (1 : Iris.Std.Qp), v) with [HEAD LIVE] as (ret) POST IST
    · iexists List.replicate (size_chunk_nat chunk) memval.Undef
      isplitl []
      · ipure_intro
        exact ⟨True.intro, List.length_replicate, by rw [Ptrofs.unsigned_repr offset OFFSET]; exact ALIGN⟩
      · simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
          Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
        iframe
    · icases POST with ⟨%mvs, %EQ, LIVE, HEAD⟩
      rcases EQ with ⟨rfl, rfl⟩
      simp only [Val.subl, Vptrofs, Archi.ptr64, if_true,
        Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), Ptrofs.sub_idem]
      simp only [Val.addl, Vptrofs, Archi.ptr64, if_true,
        Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), List.length_replicate,
        ← size_chunk_conv, offset_next chunk offset OFFSET]
      simp only [Any.upcast_downcast, FailureMode.unwrap]
      cStepsS; cStepsT
      have NEXT : 0 ≤ offset + size_chunk chunk ∧
          offset + size_chunk chunk + values.length * size_chunk chunk ≤ Ptrofs.max_unsigned := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, _root_.Int.add_mul,
          _root_.Int.one_mul] at BOUND
        omega
      have STEP := IH (offset + size_chunk chunk) NEXT (_root_.Int.dvd_add ALIGN (dvd_refl _))
      unfold src tgt at STEP
      iapply STEP
      isplitl [TAIL]
      · iexact TAIL
      · isplitl [LIVE]
        · iexact LIVE
        · isplitl [IST]
          · iexact IST
          · iintro ⟨TAIL, LIVE, IST⟩
            iapply CONT
            isplitl [HEAD TAIL]
            · rw [show encoded chunk (v :: values) = encode_val chunk v ++ encoded chunk values from rfl]
              iapply points_to_collect (Vptr b (Ptrofs.repr offset))
                (encode_val chunk v) (encoded chunk values) m 1 $$ HEAD
              simp only [Val.addl, Vptrofs, Archi.ptr64, if_true, encode_val_length,
                Ptrofs.of_int64_to_int64 _ (by simp [Archi.ptr64]), ← size_chunk_conv,
                offset_next chunk offset OFFSET]
              iexact TAIL
            · iframe

include MEMORY in
theorem allocate_values_rule (chunk : memory_chunk) (values : List val) (n : _root_.Int)
    (SIZE : n = values.length * size_chunk chunk)
    (BOUND : 0 < n ∧ n ≤ Ptrofs.max_unsigned) (ps pt : Bool)
    (ks : val → itree (crisE.{0} «Σ») R_s) (kt : val → itree (crisE.{0} «Σ») R_t) :
    iprop(Ist ∗ (∀ p, block_storage (encoded chunk values) p ∗ Ist -∗
      wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true (ks p) (kt p))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR ps pt
      (ITree.bind (src (Γ := Γ) (β := β) (τ := τ) sp
        (b <- FailureMode.ccall .N MemName.salloc n ;;
          Startup.store_values .N chunk b 0 values ;;; Ret (Vptr b Ptrofs.zero))) ks)
      (ITree.bind (tgt (Γ := Γ) (β := β) (τ := τ)
        (b <- FailureMode.ccall .U MemName.salloc n ;;
          Startup.store_values .U chunk b 0 values ;;; Ret (Vptr b Ptrofs.zero))) kt) := by
  iintro ⟨IST, CONT⟩
  simp only [src, tgt, FailureMode.ccall]
  cStepsS; cStepsT
  try iapply wsim_tau_src
  try iapply wsim_tau_tgt
  have SALLOC : PartialMap.get? sp.1 (fname.funid (fn_name MemName.salloc)) =
      fsp_some (MemA.salloc_spec («Σ» := «Σ»)) := by
    apply MEMORY.1
    simp [MemN.sp, MemA.sp, LawfulPartialMap.ofList_cons, fnsig, fn_name,
      MemName.init_mem, MemName.salloc, lookup_insert_ne, lookup_insert]
  rw [SALLOC]
  try rw [(show PartialMap.get? (∅ : specmap «Σ»).1
    (fname.funid (fn_name MemName.salloc)) = none from lookup_empty)]
  cNormS; cNormT
  cMemSalloc n with [] as (ret) POST IST
  · ipure_intro
    exact ⟨True.intro, BOUND⟩
  · icases POST with ⟨%m, %vaddr, %b, %EQ, POINTS, LIVE⟩
    rcases EQ with ⟨rfl, BLK, SZ⟩
    ihave ⟨LIVE, EQUIV⟩ := live_trivial_offset m vaddr Local 1 b BLK $$ LIVE
    ihave POINTS := equiv_point_comm vaddr (Vptr b Ptrofs.zero) 1 m _ $$ EQUIV POINTS
    simp only [Any.upcast_downcast, FailureMode.unwrap]
    cStepsS; cStepsT
    have ZERO : Ptrofs.repr 0 = Ptrofs.zero := rfl
    have LEN : n.toNat = values.length * size_chunk_nat chunk := by
      simp [SIZE, size_chunk_conv, _root_.Int.toNat_mul]
    rw [LEN]
    have STEP := store_values_rule (Γ := Γ) (β := β) (τ := τ) sp genv MEMORY fl_s fl_t Ist Ep g RR chunk b m 0 values
      (by constructor; omega; simpa only [zero_add, ← SIZE] using BOUND.2)
      (_root_.Int.dvd_zero _)
    unfold src tgt at STEP
    iapply STEP
    simp only [ZERO]
    isplitl [POINTS]
    · iexact POINTS
    · isplitl [LIVE]
      · iexact LIVE
      · isplitl [IST]
        · iexact IST
        · iintro ⟨POINTS, LIVE, IST⟩
          cNormS; cNormT
          iapply CONT $$ %(Vptr b Ptrofs.zero)
          isplitl [POINTS LIVE]
          · iunfold block_storage
            iexists m, b
            isplitl []
            · ipure_intro
              exact ⟨rfl, BLK, by rw [SZ, encoded_length, SIZE]⟩
            · iframe
          · iexact IST

include MEMORY in
theorem make_strings_rule (args : Startup.arguments)
    (VALID : ∀ bytes ∈ args, Startup.valid_string bytes)
    (ks : List val → itree (crisE.{0} «Σ») R_s)
    (kt : List val → itree (crisE.{0} «Σ») R_t) :
    iprop(Ist ∗ (∀ ps, ⌜ps.length = args.length⌝ ∗
      ([∗list] k ↦ bytes;p ∈ args;ps, block_storage (string_contents bytes) p) ∗ Ist -∗
      wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true (ks ps) (kt ps))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
      (ITree.bind (src (Γ := Γ) (β := β) (τ := τ) sp (Startup.make_strings .N args)) ks)
      (ITree.bind (tgt (Γ := Γ) (β := β) (τ := τ) (Startup.make_strings .U args)) kt) := by
  induction args generalizing ks kt with
  | nil =>
    iintro ⟨IST, CONT⟩
    simp only [Startup.make_strings, src, tgt]
    cNormS; cNormT
    iapply CONT $$ %([] : List val)
    isplitl []
    · ipure_intro; rfl
    · iframe
      iapply BigSepL2.bigSepL2_nil
      itrivial
  | cons bytes args IH =>
    have BYTES := VALID bytes (by simp)
    have REST : ∀ bs ∈ args, Startup.valid_string bs := fun bs H => VALID bs (by simp [H])
    iintro ⟨IST, CONT⟩
    simp only [Startup.make_strings, Bind.bind, Monad_itree, src_bind, tgt_bind, itreeS.bind_bind]
    unfold Startup.make_string
    iapply allocate_values_rule sp genv MEMORY fl_s fl_t Ist Ep g RR Mint8unsigned
      ((bytes ++ [Byte.zero]).map Startup.byte_value) (Startup.string_size bytes)
      (by simp [Startup.string_size, size_chunk]) BYTES.2 true true
    isplitl [IST]
    · iexact IST
    · iintro %p ⟨STRING, IST⟩
      try simp only [src_bind, tgt_bind, itreeS.bind_bind]
      iapply IH REST
      isplitl [IST]
      · iexact IST
      · iintro %ps ⟨%LEN, STRINGS, IST⟩
        simp only [src_ret, tgt_ret, itreeS.bind_ret_l]
        iapply CONT $$ %(p :: ps)
        isplitl []
        · ipure_intro; simp [LEN]
        · isplitl [STRING STRINGS]
          · iapply BigSepL2.bigSepL2_cons.2
            isplitl [STRING]
            · unfold string_contents
              iexact STRING
            · iexact STRINGS
          · iexact IST

include MEMORY in
theorem construct_rule (args : Startup.arguments) (VALID : Startup.valid_input args)
    (ks : List val → itree (crisE.{0} «Σ») R_s)
    (kt : List val → itree (crisE.{0} «Σ») R_t) :
    iprop(Ist ∗ (∀ argv, ArgvStorage args argv ∗ Ist -∗
      wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
        (ks [Vint (Int.repr (Startup.argc args)), argv])
        (kt [Vint (Int.repr (Startup.argc args)), argv]))) ⊢
    wsim (Γ := Γ) (β := β) fl_s fl_t Ist Ep g R_s R_t RR true true
      (ITree.bind (src (Γ := Γ) (β := β) (τ := τ) sp (Startup.construct .N args)) ks)
      (ITree.bind (tgt (Γ := Γ) (β := β) (τ := τ) (Startup.construct .U args)) kt) := by
  iintro ⟨IST, CONT⟩
  simp only [Startup.construct, if_pos VALID, Bind.bind, Monad_itree,
    src_bind, tgt_bind, itreeS.bind_bind]
  iapply make_strings_rule sp genv MEMORY fl_s fl_t Ist Ep g RR args VALID.2.1
  isplitl [IST]
  · iexact IST
  · iintro %ps ⟨%LEN, STRINGS, IST⟩
    unfold Startup.make_array
    iapply allocate_values_rule sp genv MEMORY fl_s fl_t Ist Ep g RR Mptr
      (ps ++ [Vnullptr]) (Startup.array_size args)
      (by simp [Startup.array_size, Startup.argc, LEN]) VALID.2.2 true true
    isplitl [IST]
    · iexact IST
    · iintro %argv ⟨ARRAY, IST⟩
      simp only [src_ret, tgt_ret, itreeS.bind_ret_l]
      iapply CONT $$ %argv
      isplitl [STRINGS ARRAY]
      · iunfold ArgvStorage
        iexists ps
        isplitl []
        · ipure_intro; exact LEN
        · iframe
      · iexact IST
end
end ClightPlus.StartupProof
