module
public import ClightPlus.Compiler.ClightPlusFailureMode
public import ClightPlus.Mem.ClightPlusMemHeader
@[expose] public section
namespace ClightPlus.Startup
open CRIS itreeS
open scoped itreeS.ITreeNotations
abbrev arguments := List (List Byte.int)
inductive input where
  | Legacy
  | Argv (args : arguments)

def argc (args : arguments) : _root_.Int := args.length
def string_size (bytes : List Byte.int) : _root_.Int := bytes.length + 1
def array_size (args : arguments) : _root_.Int := (argc args + 1) * size_chunk Mptr

def valid_string (bytes : List Byte.int) : Prop :=
  (∀ b ∈ bytes, b ≠ Byte.zero) ∧ 0 < string_size bytes ∧ string_size bytes ≤ Ptrofs.max_unsigned

def valid_input (args : arguments) : Prop :=
  (0 ≤ argc args ∧ argc args ≤ Int.max_signed) ∧
  (∀ bytes ∈ args, valid_string bytes) ∧
  0 < array_size args ∧ array_size args ≤ Ptrofs.max_unsigned

instance (bytes : List Byte.int) : Decidable (valid_string bytes) := by
  unfold valid_string
  infer_instance
instance (args : arguments) : Decidable (valid_input args) := by
  unfold valid_input
  infer_instance

def byte_value (b : Byte.int) : val := Vint (Int.repr (Byte.unsigned b))

variable {«Σ» : GRA.{1}}
noncomputable section

def store_values (mode : FailureMode.t) (chunk : memory_chunk) (b : block)
    (offset : _root_.Int) : List val → itree (crisE.{0} «Σ») Unit
  | [] => Ret ()
  | v :: rest => do
      FailureMode.ccall mode MemName.store (chunk, Vptr b (Ptrofs.repr offset), v)
      store_values mode chunk b (offset + size_chunk chunk) rest

def make_string (mode : FailureMode.t) (bytes : List Byte.int) : itree (crisE.{0} «Σ») val := do
  let b ← FailureMode.ccall mode MemName.salloc (string_size bytes)
  store_values mode Mint8unsigned b 0 ((bytes ++ [Byte.zero]).map byte_value)
  Ret (Vptr b Ptrofs.zero)

def make_strings (mode : FailureMode.t) : arguments → itree (crisE.{0} «Σ») (List val)
  | [] => Ret []
  | bytes :: rest => do
      let p ← make_string mode bytes
      let ps ← make_strings mode rest
      Ret (p :: ps)

def make_array (mode : FailureMode.t) (n : _root_.Int) (ps : List val) : itree (crisE.{0} «Σ») val := do
  let b ← FailureMode.ccall mode MemName.salloc n
  store_values mode Mptr b 0 (ps ++ [Vnullptr])
  Ret (Vptr b Ptrofs.zero)

def construct (mode : FailureMode.t) (args : arguments) : itree (crisE.{0} «Σ») (List val) :=
  if valid_input args then do
    let ps ← make_strings mode args
    let argv ← make_array mode (array_size args) ps
    Ret [Vint (Int.repr (argc args)), argv]
  else FailureMode.fail mode
end
end ClightPlus.Startup
