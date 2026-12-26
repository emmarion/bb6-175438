From L3 Require lin3e550_first lin3e572_depth lin3e572_real lin3e572_step lin3e573_guard lin3e584_row lin3e597_cut lin3e597_link.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e584_row lin3e550_first lin3e572_step lin3e597_cut lin3e572_real lin3e573_guard lin3e572_depth lin3e597_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile.
From L3 Require Import lin3e597_link.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e566_stream.rowGap lin3e570_slots.feeAt.
From L3 Require Import lin3e584_row lin3e572_step.
Local Open Scope nat_scope.
Lemma fourth_relation k x y : 7<=k -> firstPrice k x -> thirdLimit k x y ->
 nextRow (desc (thirdData k 0)) (profile k 0).
Proof.
 intros K X Y. rewrite profile_zero.
 exact (proj1 (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))).
Qed.
