/-
Copyright (c) 2026 CRIS-Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClightPlus.ProofMode.ClightPlusHoareCall
public import ClightPlus.Mem.ClightPlusMemA
public import ClightPlus.ProofMode.CProofMode

@[expose] public section

/-! Memory contract calls use the general call rule and retain its shared-state
invariant. The continuation receives the operation's ownership postcondition.
-/
namespace ClightPlus
open CRIS Iris BI Iris.Std Iris.ProofMode Lean

macro "cMemSalloc" n:term " with " "[" hyps:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic =>
  `(tactic| (
    cNormS; cNormT
    try unfold MemA.salloc_spec
    cHoareCallS $n with [$hyps*] as ($ret) $post $ist
    all_goals try simp only [MemA.salloc_spec, fspec_simple, fspec_mk]
  ))

macro "cMemLoad" m:term " with " "[" hyps:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic =>
  `(tactic| (
    cNormS; cNormT
    try unfold MemA.load_spec
    cHoareCallS $m with [$hyps*] as ($ret) $post $ist
    all_goals try simp only [MemA.load_spec, fspec_simple, fspec_mk]
  ))

macro "cMemStore" m:term " with " "[" hyps:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic =>
  `(tactic| (
    cNormS; cNormT
    try unfold MemA.store_spec
    cHoareCallS $m with [$hyps*] as ($ret) $post $ist
    all_goals try simp only [MemA.store_spec, fspec_simple, fspec_mk]
  ))

macro "cMemSfree" " with " "[" hyps:ident* "]"
    " as " "(" ret:rcasesPat ")" post:ident ist:ident : tactic =>
  `(tactic| (
    cNormS; cNormT
    try unfold MemA.sfree_spec
    cHoareCallS () with [$hyps*] as ($ret) $post $ist
    all_goals try simp only [MemA.sfree_spec, fspec_simple, fspec_mk]
  ))

end ClightPlus
