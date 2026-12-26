From L3 Require lin3e213_train lin3e230_cost lin3e251_deposit lin3e253_space lin3e254_affine lin3e254_loop lin3e254_series lin3e257_budget lin3e257_gate lin3e267_law lin3e271_full lin3e272_bounds lin3e272_lift lin3e272_pass lin3e273_local lin3e274_gap lin3e274_return lin3e34_tr lin3e39_inst lin3e40_w4 lin3e41_fin lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e34_tr lin3e230_cost lin3e42_fast lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e274_return lin3e40_w4 lin3e251_deposit lin3e271_full lin3e274_gap lin3e272_bounds lin3e272_pass lin3e272_lift lin3e267_law lin3e254_series lin3e254_affine lin3e254_loop lin3e253_space lin3e41_fin lin3e257_gate lin3e257_budget lin3e273_local lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fourthD ka k := d4K ka (ka+9) (S (ka+9)) k.
Lemma fourth_fields ka v b :
 brief (full4 ka v b) =
 (1%nat,six4 ka,Some (train_cost (front4 ka) v (shift4 ka 1 v)),
    Some (savedGap (front4 ka) v b)).
Proof.
 unfold savedGap. rewrite <-nat_N_Z. reflexivity.
Qed.
Lemma fourth_cap ka v : series4 ka v 3 -> fourth_out ka v<=M4K ka.
Proof.
 intro S0. destruct (S0 0%nat ltac:(lia)) as ((_ & B & U) & _).
 assert (B0:0<=v) by (change (lo4K ka<=v) in B;unfold lo4K in B;lia).
 pose proof (proj2 (S0 3%nat ltac:(lia))) as V.
 unfold capS in V. cbn [length] in V. rewrite !Z.pow_0_r,!Z.mul_1_l in V.
 assert (L:4<=lamT 2) by (vm_compute;discriminate).
 exact (proj1 (proj2 (proj2 (three_steps (lamT 2) (kapT ka 2) (M4K ka) v
   (shift4 ka 1 v) (shift4 ka 2 v) (shift4 ka 3 v) L B0
   eq_refl eq_refl eq_refl U V)))).
Qed.
Local Opaque lin3e9_unit.KR lin3e229_hit.hitValue train_cost lin3e39_link.scG lin3e257_exit.exitR shift4 fourth_out lamT kapT.
Lemma paid_fourth ka e v b k :
 (3<=ka)%nat -> (front4 ka+front4 ka+7<=e)%nat -> p4 e<=3*Z.of_nat b ->
 series4 ka v 3 ->
 frozenLifts (contactWidth ka) (ka+9) k (target ka 1) ->
 payable (fourthD ka k) (shift4 ka 2 v) (brief (full4 ka v b)).
Proof.
 intros K L B H F.
 destruct (fourth_bounds ka v H) as (R & _ & _ & _ & E).
 destruct (fourth_pass ka v k K H F) as (A & U & W).
 rewrite fourth_fields. cbn [payable].
 set (d:=fourthD ka k).
 assert (EX:outR d (shift4 ka 2 v) 1=fourth_out ka v) by exact E. rewrite EX.
 split;[exact (fourth_cap ka v H)|].
 split.
 - refine (conj A (conj U _)). apply orb_true_iff. right. exact W.
 - split.
   + change (0<=thirdGap (front4 ka) (savedGap (front4 ka) v b)).
     pose proof (saved_fourth ka e v b K L B H). pose proof (four_pos e). lia.
   + assert (T:4*M4K ka<=4^Z.of_nat (front4 ka)).
     { rewrite front_eq. unfold M4K. lia. }
     exact (return_reserve (front4 ka) (M4K ka) (fourth_out ka v)
       (train_cost (front4 ka) v (shift4 ka 1 v)) (regA_PL ka 3 K)
       T (Z.le_trans _ _ _ (proj1 R) (proj2 R)) U).
Qed.
