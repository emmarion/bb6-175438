From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e302_rise lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e305_room lin3e311_initial lin3e309_factors lin3e309_cost lin3e309_five lin3e308_clock lin3e308_narrow lin3e259_block.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma numerical_weight :
 2^2140*meter 5 8 144<=base_power 5<=2^2141*meter 5 8 144.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Definition weight0 := root_value 5 8 144.
Definition weight1 := upward (PL 5 1) (lamT 0) 78 weight0.
Definition weight2 := upward (PL 5 2) (lamT 1) 18 weight1.
Lemma initial_constant l k r S : 2<=l -> 0<=r -> 2^2066*vL l k r<=S ->
 0<=vL l k r -> k<=S.
Proof.
 intros L R B U. assert (A:vL l k r<=S) by lia. unfold vL in A. nia.
Qed.
Local Opaque currentR kap2K vL.
Lemma scale_zero ka : lam2*root_power ka=row_scale ka 0.
Proof. reflexivity. Qed.
Lemma start_limits :
 0<=weight0 /\ 2^2066*weight0<=row_scale 5 0 /\
 row_scale 5 0<=2^2072*weight0 /\ kapT 5 0<=row_scale 5 0.
Proof.
 pose proof (ratio_positive 5 8 144 ltac:(lia) (five_exp 144)) as [P [X V]].
 pose proof (initial_amount _ _ _ _ lam2 P X ltac:(clear;unfold lam2;lia)
     (root_ratio 5 8 144 ltac:(clear;lia) (five_exp 144)) numerical_weight) as [U L].
 rewrite scale_zero in U,L.
 split;[exact V|]. split;[exact U|]. split;[exact L|].
 exact (initial_constant lam2 (kap2K 5) (currentR 5 8 144) (row_scale 5 0)
  ltac:(clear;unfold lam2;lia) (five_nonnegative 144) U V).
Qed.
