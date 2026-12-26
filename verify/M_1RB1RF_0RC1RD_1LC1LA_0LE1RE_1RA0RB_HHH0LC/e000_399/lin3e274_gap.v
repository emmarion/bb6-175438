From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e34_tr lin3e227_upper lin3e230_cost lin3e38_sz lin3e42_fast lin3e214_end lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e230_tight lin3m2_ahalf lin3e251_deposit lin3e272_bounds lin3e254_series lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition savedGap P x b :=
 let q:=(2*S P+2)%nat in
 Z.to_N (Z.of_nat b-4-(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-
   psi (FE q tE) 0)-Z.of_nat (cOv q)).
Lemma saved_lower P x b :
 RegA P -> 4*x<=4^Z.of_nat P ->
 Z.of_nat b-3072*(p4 P*p4 P)<=thirdGap P (savedGap P x b).
Proof.
 intros D H.
 destruct (cost_child P D) as (_ & _ & C).
 pose proof (cost_merge _ _ D H) as M.
 assert (K:0<=KR P+tollL P).
 { unfold tollL. rewrite (KR_R P (proj1 D)),(UK_R P (proj1 D)).
   pose proof (L_A P (proj1 D)). pose proof (n_A P (proj1 D)).
   pose proof (A_big P (proj1 D)). lia. }
 unfold thirdGap,savedGap. cbv zeta. unfold MRof in M.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 lia.
Qed.
Lemma saved_margin P e b x :
 RegA P -> 4*x<=4^Z.of_nat P ->
 (P+P+7<=e)%nat -> p4 e<=3*Z.of_nat b ->
 p4 e<=8*thirdGap P (savedGap P x b).
Proof.
 intros R U L B.
 pose proof (saved_lower P x b R U).
 pose proof (compare_p4 _ _ L) as D. rewrite !p4plus in D.
 change (p4 7) with 16384 in D. lia.
Qed.
Lemma saved_fourth ka e v b :
 (3<=ka)%nat -> (front4 ka+front4 ka+7<=e)%nat -> p4 e<=3*Z.of_nat b ->
 series4 ka v 3 ->
 p4 e<=8*thirdGap (front4 ka) (savedGap (front4 ka) v b).
Proof.
 intros K L B S0.
 destruct (fourth_bounds ka v S0) as ([_ A] & _ & _ & D & _).
 exact (saved_margin (front4 ka) e b v (regA_PL ka 3 K) ltac:(lia) L B).
Qed.
