From BusyCoq Require BB62.
From L3 Require lin3e20_zone lin3e216_room lin3e221_next lin3e224_class lin3e224_margin lin3e228_loop lin3e236_deposit lin3e236_turns lin3e237_amount lin3e238_guard lin3e35_kap lin3e83_law lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e228_loop lin3e236_turns lin3e236_deposit lin3e237_amount.
Import ListNotations.
From L3 Require Import lin3e221_next lin3e83_law lin3e224_class lin3e224_margin lin3e238_guard lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window64_far : window 5 49 10 16.
Proof.
 split;[unfold largeExp;lia|]. split;[lia|].
 unfold margin,smallIndex,pK. rewrite P0K_5. apply Z.leb_le. vm_compute. reflexivity.
Qed.
Lemma enough3 n h : (p4 (depositSize n)<=3*Z.of_nat h)%Z -> 4100<=h.
Proof.
 intro H. pose proof (proj1 (deposit_scale n)) as D.
 pose proof (compare_p4 7 (depositSize n) ltac:(unfold front3,Pnx in D;lia)) as R.
 change (16384<=p4 (depositSize n))%Z in R. lia.
Qed.
Lemma guard64 rs y : length rs=2 -> ready4 5 49 10 rs y ->
 allows3 5 (budget3 5 (last rs 0%Z)).
Proof.
 intros Len H.
 exact (guard3 5 49 10 rs y 16 ltac:(clear;lia)
   ltac:(intro Q;rewrite Q in Len;discriminate) (proj1 (proj1 H)) window64_far
   ltac:(rewrite Len;clear;lia) ltac:(rewrite Len;clear;lia)).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque P0K PK Loop lin3e228_free.Aligned lin3e227_relay.balanceAt lin3e229_test.passesU lin3e230_fire.third.
Local Opaque lin3e234_scale.even3 depositSize lin3e236_back.issued triple lin3e236_back.stored3 lin3e236_push.after3 lin3e236_fresh.freshL.
Local Opaque ready4 lin3e237_affine.synced balance3 budget3 lin3e237_affine.next3.
Local Opaque allows3.
