From L3 Require lin3e221_loop lin3e255_tick lin3e257_gate lin3e257_measured lin3e259_block lin3e259_index lin3e259_move lin3e259_origin lin3e263_age lin3e27_geo lin3e283_age lin3e283_live lin3e283_scheme lin3e302_pure lin3e308_clock lin3e309_factors lin3e309_orbit lin3e313_five lin3e313_peel lin3e319_cut lin3e320_product lin3e38_k2 lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e27_geo lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e263_age lin3e259_index lin3e257_measured lin3e259_origin lin3e283_age lin3e313_peel lin3e38_k2 lin3e313_five lin3e302_pure lin3e309_factors lin3e309_orbit lin3e308_clock lin3e259_move.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e320_product.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque factor vL lamNext lin3e227_relay.balanceAt.
Theorem dated_product n N l Rt v f tail A z Q top c :
 let d:=lowD (level n) v in let ds:=d::f::tail in
 let r:=currentR (level n) A Q in let t:=countAt (source z) Q in
 TowD ds -> DatedInv n N l Rt ds A z Q top c -> clockAt Q=O ->
 (lamNext (dlam d)*dlam d^Z.of_nat t)*vL (dlam f) (dkap f) (next_cash d z Q r)=
 factor (dP d) (dlam d)*muL (dlam d)^Z.of_nat (t-1)*vL (dlam d) (dkap d) r.
Proof.
 intros d ds r t D [X T] C. fold r in X,T.
 destruct (rows_at ds z Q r top) as [|s u];[exact (False_rect _ (proj1 (proj2 T)))|].
 exact (zero_product d f tail s u z Q r top D (hres2_K (level n) ltac:(unfold level;lia))
  (proj1 T) (proj2 (proj1 (proj2 T))) X C).
Qed.
Lemma same_input d z Q Y r s :
 clockAt Q=O -> clockAt Y=3%nat ->
 countAt (source z) Y=(countAt (source z) Q+2)%nat ->
 LvD d -> s=scaleR d (scaleR d (scaleR d r)) ->
 next_cash d z Y s=next_cash d z Q r.
Proof.
 intros A B E D ->. unfold next_cash,incoming,originLast. rewrite A,B,E.
 rewrite !prior_scale by exact D.
 replace (priorN 3 (countAt (source z) Q+2)) with (priorN 0 (countAt (source z) Q))
    by (unfold priorN;change ((3+1)/2)%nat with 2%nat;change ((0+1)/2)%nat with 0%nat;lia). reflexivity.
Qed.
Local Transparent lowD.
Lemma root_step Q :
 currentR 5 8 (Q+1)=scaleR (lowD 5 3) (currentR 5 8 Q).
Proof.
 pose proof (value_orbit 5 8 Q 1 ltac:(lia) ltac:(lia) (five_exp Q)) as H.
 unfold root_value in H. change (Z.of_nat 1) with 1 in H. rewrite Z.pow_1_r in H.
 exact (proj2 (vL_aff lam2 ltac:(clear;unfold lam2;lia) (kap2K 5) (currentR 5 8 Q) (currentR 5 8 (Q+1))) H).
Qed.
Lemma same_middle :
 middle_cash=next_cash (lowD 5 3) stamp5 192 (currentR 5 8 192).
Proof.
 refine (same_input (lowD 5 3) stamp5 192 195 _ _ eq_refl eq_refl eq_refl
    (root_ok 5 10 11 3 ltac:(lia)) _).
 rewrite <- (root_step 192),<-(root_step (192+1)),<-(root_step (192+1+1)). reflexivity.
Qed.
