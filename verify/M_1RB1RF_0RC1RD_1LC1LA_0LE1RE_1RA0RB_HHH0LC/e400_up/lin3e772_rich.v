From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e34_tr lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP.
From L3 Require Import lin3e42_fast lin3e227_upper lin3e230_cost lin3e230_tight lin3e288_reserve lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque tollL.
Lemma full_paid P x G a :
 RegA P -> rich P G -> 0<=a -> 12*Z.of_nat P+16+4*x<=24*4^Z.of_nat P ->
 MRof P x<=Z.of_N (hold P G a)-4.
Proof.
 intros R H L B.
 pose proof (cost_merge P 0 R ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia)) as M.
 unfold rich in H. rewrite p4_eq in H,M.
 assert (Eq:MRof P x=MRof P 0+128*4^Z.of_nat P*x).
 { unfold MRof. ring. }
 rewrite Eq. unfold hold,gz.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 set (X:=4^Z.of_nat P) in *. nia.
Qed.
