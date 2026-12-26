From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e27_geo lin3e302_rise lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e305_room lin3e309_factors lin3e311_bounds lin3e83_law lin3e434_root lin3e434_amount lin3e434_bits lin3e432_window lin3e308_gate lin3e224_guard lin3e228_loop lin3e38_fin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition input_weight ka i t := vL lam2 (kap2K ka) (balanceAt ka i t).
Lemma kappa_bound l k r B e :
 2<=l -> 0<=r -> 0<=e -> 0<=vL l k r -> 2^e*vL l k r<=B -> k<=B.
Proof.
 intros H R E N U. eapply Z.le_trans;[|exact U].
 apply Z.le_trans with (vL l k r);[unfold vL;nia|].
 rewrite <-Z.mul_1_l at 1. apply Z.mul_le_mono_nonneg_r;[exact N|apply (Z.pow_le_mono_r 2 0);lia].
Qed.
Local Opaque kap2K amount row_scale.
Lemma incoming_band ka i t b j :
 (3<=ka)%nat -> window ka i t j -> 74<=b ->
 2^b*amount ka i t<=base_power ka<=2^(b+1)*amount ka i t ->
 let V:=input_weight ka i t in
 0<=V /\ 2^(b-74)*V<=row_scale ka 0 /\ row_scale ka 0<=2^(b-68)*V /\
 kapT ka 0<=row_scale ka 0.
Proof.
 intros K W B H V.
 destruct (window_checks _ _ _ _ K W 0%nat (Nat.le_0_l _)) as (C & M & D).
 rewrite !Nat.add_0_r in C,M,D.
 pose proof (upper_guard ka i t K C M D) as All.
 assert (A:0<=balanceAt ka i t).
 { apply Z.le_trans with (lo2K ka).
   - unfold lo2K. apply N2Z.is_nonneg.
   - exact (proj1 (proj2 All)). }
 pose proof (proj2 (proj2 (proj2 All))) as N.
 assert (P:0<base_power ka) by (unfold base_power,pK;apply Z.pow_pos_nonneg;clear;lia).
 assert (X:0<root_power ka) by (unfold root_power;apply Z.pow_pos_nonneg;clear;lia).
 destruct (amount_interval _ _ _ _ lam2 b B P X ltac:(clear;unfold lam2;lia)
     (root_ratio_at _ _ _ K D) H) as [U L]. rewrite scale_zero in U,L.
 split;[exact N|]. split;[exact U|]. split;[exact L|].
 exact (kappa_bound lam2 (kap2K ka) (balanceAt ka i t) _ (b-74)
   ltac:(clear;unfold lam2;lia) A ltac:(clear - B;lia) N U).
Qed.
Definition W0 := input_weight 6 5108 1275.
Definition W1 := upward (PL 6 1) (lamT 0) 318 W0.
Definition W2 := upward (PL 6 2) (lamT 1) 78 W1.
Definition W3 := upward (PL 6 3) (lamT 2) 18 W2.
Lemma start_six :
 0<=W0 /\ 2^8326*W0<=row_scale 6 0 /\ row_scale 6 0<=2^8332*W0 /\
 kapT 6 0<=row_scale 6 0.
Proof.
 exact (incoming_band 6 5108 1275 8400 2 ltac:(lia) (proj2 (window_5124 2) ltac:(lia))
   ltac:(lia) base_bits).
Qed.
