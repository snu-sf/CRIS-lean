/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Iris.Std.RocqPorting

/-! # `ltac2_lib`

The Rocq file is primarily Ltac2 infrastructure. This module preserves the
ordinary declarations exported by its `TEST` module.
-/

@[expose] public section

namespace CRIS.TEST

@[rocq_alias TEST.Foo]
class Foo (n : Nat) : Prop where

@[rocq_alias TEST.mk_Foo, reducible]
def mk_Foo (n : Nat) : Foo n := {}

@[rocq_alias TEST.foo, reducible]
def foo : Foo 3 := mk_Foo 3

@[rocq_alias TEST.Bar]
class Bar (A : Type u) (a : A) : Type u where
  Bar_contents : A

@[rocq_alias TEST.mk_Bar, reducible]
def mk_Bar (A : Type u) (a : A) (Bar_contents : A) : Bar A a :=
  ⟨Bar_contents⟩

@[rocq_alias TEST.Bar_contents, reducible]
def Bar_contents (A : Type u) {a : A} {Bar : Bar A a} : A :=
  Bar.Bar_contents

@[rocq_alias TEST.bar, reducible]
def bar (A : Type u) (a b : A) : Bar A a := mk_Bar A a b

attribute [instance] foo

instance (A : Type u) (a : A) : Bar A a := bar A a a

end CRIS.TEST
