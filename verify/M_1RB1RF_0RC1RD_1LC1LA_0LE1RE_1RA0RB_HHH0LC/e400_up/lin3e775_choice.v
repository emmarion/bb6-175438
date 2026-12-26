From L3 Require lin3e38_lvl lin3e768_choose lin3e772_index lin3e772_test lin3e774_residue.
From Coq Require Import String List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e729_inner.beforeTwo.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonY lin3e653_start.horizonX lin3e570_row.rowPrice lin3e227_upper.tollL.
From L3 Require Import lin3e768_choose lin3e772_index lin3e772_test lin3e774_residue.
Local Open Scope nat_scope.
Local Opaque chargeAt scale PL.
Definition takeShort k :=
 andb (extra k) (Z.ltb (352*scale (PL k 3)) (15*chargeAt (PL k 3) (excessPrice k))).
