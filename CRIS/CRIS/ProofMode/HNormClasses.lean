/-
Copyright (c) 2026 Software Foundations Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Iris.Std.RocqPorting

@[expose] public section

/-! # Head-normalization typeclasses

Lean port of `theories/proofmode/HNormClasses.v`.
-/

namespace CRIS

section HNORM_BOOL

@[rocq_alias HNormBool]
class HNormBool (a : Bool) (b : semiOutParam Bool) : Prop where
  HNormBool_equal : a = b

end HNORM_BOOL

section HNORM_EXPAND

/-- An instance must completely expand its outer head: its right-hand side
must not require another `HNormExpand` step. -/
@[rocq_alias HNormExpand]
class HNormExpand {A : Type u} (x : A) (y : outParam A) : Prop where
  HNormExpand_equal : x = y

@[rocq_alias HNormExpand_apply]
theorem HNormExpand_apply {A : Type u} {x y : A} [H : HNormExpand x y]
    (rhs : A) : y = rhs → x = rhs := by
  intro EQ
  exact H.HNormExpand_equal.trans EQ

end HNORM_EXPAND

section HNORM_CONTEXT

/-- A normalizable one-hole context. -/
@[rocq_alias HNormContext]
class HNormContext {A : Type u} {B : outParam (Type v)}
    (a : A) (K : outParam (B → A)) (b : outParam B) : Prop where
  HNormContext_equal : a = K b

@[rocq_alias HNormContextRes]
structure HNormContextRes {A : Type u} {B : Type v}
    (K : B → A) (b b' : B) (rhs : A) : Prop where
  HNormContextRes_goal1 : b = b'
  HNormContextRes_goal2 : K b' = rhs

@[rocq_alias HNormContext_apply]
theorem HNormContext_apply {A : Type u} {B : Type v}
    {a : A} {K : B → A} {b : B} [H : HNormContext a K b]
    (b' : B) (rhs : A) : HNormContextRes K b b' rhs → a = rhs := by
  intro RES
  exact H.HNormContext_equal.trans
    ((congrArg K RES.HNormContextRes_goal1).trans RES.HNormContextRes_goal2)

end HNORM_CONTEXT

section HNORM_REDUCE

/-- `continue` requests continued normalization after the reduction. -/
@[rocq_alias HNormReduce]
class HNormReduce {A : Type u} {B : Type v}
    (K : A → B) (a : A) (b : outParam B)
    («continue» : outParam Bool) : Prop where
  HNormReduce_equal : K a = b

@[rocq_alias HNormReduceRes]
structure HNormReduceRes {B : Type v}
    (b : B) («continue» : Bool) (rhs : B) : Prop where
  HNormReduceRes_goal1 : b = rhs

@[rocq_alias HNormReduce_apply]
theorem HNormReduce_apply {A : Type u} {B : Type v}
    {K : A → B} {a : A} {b : B} {«continue» : Bool}
    [H : HNormReduce K a b «continue»]
    (rhs : B) : HNormReduceRes b «continue» rhs → K a = rhs := by
  intro RES
  exact H.HNormReduce_equal.trans RES.HNormReduceRes_goal1

end HNORM_REDUCE

section HNORM_FINISH

/-- A finish instance refolds one normalized head into its public form. -/
@[rocq_alias HNormFinish]
class HNormFinish {A : Type u} (x : A) (y : outParam A) : Prop where
  HNormFinish_equal : x = y

@[rocq_alias HNormFinish_apply]
theorem HNormFinish_apply {A : Type u} {x y : A} [H : HNormFinish x y]
    (rhs : A) : y = rhs → x = rhs := by
  intro EQ
  exact H.HNormFinish_equal.trans EQ

end HNORM_FINISH

end CRIS
