/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CRIS.Examples.Sequential.ImpSystem.Imp.ImpPrelude
public import CRIS.Modules.SMod
public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Memory function signatures

Lean port of `sequential/imp_system/mem/MemHeader.v`.
-/

namespace CRIS

open itreeS
open Iris.Std
open scoped itreeS.ITreeNotations

noncomputable section

namespace MemHdr

@[rocq_alias MemHdr.alloc]
def alloc.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "MemAtom.alloc" imp_fun_t

@[rocq_alias MemHdr.free]
def free.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "MemAtom.free" imp_fun_t

@[rocq_alias MemHdr.load]
def load.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "MemAtom.load" imp_fun_t

@[rocq_alias MemHdr.store]
def store.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "MemAtom.store" imp_fun_t

@[rocq_alias MemHdr.cmp]
def cmp.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "MemAtom.cmp" imp_fun_t

@[rocq_alias MemHdr.cas]
def cas.{g} : fnsig_t (List val.{g}) val.{g} :=
  fnsig "MemAtom.cas" imp_fun_t

@[rocq_alias MemHdr.exports]
def exports : GSet String :=
  LawfulSet.ofList [fn_name alloc.{0}, fn_name free.{0}, fn_name load.{0},
    fn_name store.{0}, fn_name cmp.{0}, fn_name cas.{0}]

@[rocq_alias MemHdr.faa]
def faa {E : CRIS.iEvent.{g}} [callE.{g} -< E] [coreE.{g} -< E]
    (l : List val.{g}) : itree E val.{g} :=
  v_raw <- ccallU (E := E) MemHdr.load.{g} l ;;
  v <- ((pargs [Tint] [v_raw])?) ;;
  r <- ccallU (E := E) MemHdr.store.{g} (l ++ [Vint (v.down + 1)]) ;;
  Ret (E := E) (R := val.{g}) v_raw

end MemHdr

namespace memGSEnv

@[rocq_alias memGSEnv.t]
def t.{g} : GEnv.t.{g} :=
  [(fn_name MemHdr.alloc.{g}, (Gfun : gdef.{g})↑),
   (fn_name MemHdr.free.{g}, (Gfun : gdef.{g})↑),
   (fn_name MemHdr.load.{g}, (Gfun : gdef.{g})↑),
   (fn_name MemHdr.store.{g}, (Gfun : gdef.{g})↑),
   (fn_name MemHdr.cmp.{g}, (Gfun : gdef.{g})↑),
   (fn_name MemHdr.cas.{g}, (Gfun : gdef.{g})↑)]

end memGSEnv

end

end CRIS
