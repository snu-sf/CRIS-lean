module
public import ClightPlus.Compiler.ClightPlusStartup
public import ClightPlus.Mem.ClightPlusMemA
@[expose] public section
namespace ClightPlus.StartupSpec
open CRIS Iris BI Iris.Std

def encoded (chunk : memory_chunk) (values : List val) : List memval :=
  (values.map (encode_val chunk)).flatten

def string_contents (bytes : List Byte.int) : List memval :=
  encoded Mint8unsigned ((bytes ++ [Byte.zero]).map Startup.byte_value)

noncomputable section
variable {«Σ» : GRA.{1}} [clightmemGS «Σ»]

def block_storage (contents : List memval) (p : val) : iProp «Σ» :=
  iprop(∃ (m : metadata) (b : block),
    ⌜p = Vptr b Ptrofs.zero ∧ m.blk = some b ∧ m.sz = (contents.length : _root_.Int)⌝ ∗
    (p ↦[m, (1 : Iris.Std.Qp)] contents) ∗ (live[m, Local, (1 : Iris.Std.Qp)] p))

def ArgvStorage (args : Startup.arguments) (argv : val) : iProp «Σ» :=
  iprop(∃ ps : List val, ⌜ps.length = args.length⌝ ∗
    ([∗list] k ↦ bytes;p ∈ args;ps, block_storage (string_contents bytes) p) ∗
    block_storage (encoded Mptr (ps ++ [Vnullptr])) argv)
end
end ClightPlus.StartupSpec
