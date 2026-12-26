From L3 Require lin3xs8_band lin3xs8_stop lin3xf5_kid lin3xs4_stop lin3e668_law lin3e670_initial lin3e699_pin lin3e787_stop lin3f01_guard lin3i45_band lin3v04_band lin3v08_fold lin3v15_empty lin3w02_s16gen lin3w13_rootg lin3w14_rootg lin3w15_turn lin3w17_turn lin3w22_mid lin3w23_turn32 lin3w24_rootg lin3w24_turn35 lin3w26_turn44 lin3w27_under lin3w32_low lin3w32_turn68 lin3w41_band lin3w43_contact lin3w48_c_w43_level lin3x05_case.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e309_factors lin3e546_gate lin3e547_product lin3e555_order lin3e671_law lin3e697_power lin3e696_last lin3e695_law lin3e259_index lin3e92_crossz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate Z.pow.
From L3 Require Import lin3i04_start lin3e699_guard lin3e547_product lin3i20_start lin3i23_num lin3e695_law.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_fast.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn pK P0K Yq.
Local Notation measured := lin3e699_pin.measured.
Definition scaleT (k:nat) : Z := 23*Z.of_N (lK k)+4.
Local Notation lastTurn := lin3e699_guard.lastTurn.
(* lin3xs8: the computed test of the full-merge MergeFour band (75/11 < R <= 160) and its STOP part instance for the product checker.  Not a statement that the machine never halts. *)
Definition fullT (k:nat) (Q:Z) : bool := (1<=?Q) &&& lin3y03_num.ltT k Q (75*(1021*256*1021)) 11 &&& lin3y03_num.geT k Q (160*(1021*256*1021)) 1.
Theorem full_ok k Q : (7<=k)%nat -> fullT k Q=true -> Z.of_nat (lastTurn k)=Q /\ lin3xs8_band.fullFour k (lastTurn k).
Proof.
 intros K H. unfold fullT in H. apply lin3y03_num.both in H. destruct H as (H & B). apply lin3y03_num.both in H. destruct H as (Q1 & A). apply Z.leb_le in Q1.
 assert (X:0<=pK k) by (rewrite lin3y03_num.scale_ok;exact (lin3y03_num.scale_nn k)).
 pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl X) as W. pose proof (lin3y03_num.meas_pos k Q) as P. pose proof (lin3y03_num.q_val Q Q1) as V.
 apply (lin3y03_num.lt_ok k Q K Q1) in A;[|discriminate|discriminate].
 apply (lin3y03_num.ge_ok k Q K Q1) in B;[|discriminate|discriminate].
 assert (W':lin3xs8_band.fullFour k (Z.to_nat Q)) by (unfold lin3xs8_band.fullFour;cbv zeta;clear - A B;lia).
 pose proof (lin3xs8_band.full_date k _ K W') as E. rewrite E. split;[exact V|exact W'].
Qed.
(* the STOP part, marker 0 gone at S q: one visit more than the last turn *)
Theorem full_gone_stop n0 z Q : let k:=lin3e221_loop.level (S n0) in
 k=(z+7)%nat -> (1<=z)%nat -> 64<=pK k -> (k mod 4=2 \/ k mod 4=3)%nat -> fullT k Q=true -> lin3xf5_kid.overT k Q=true ->
 (rootDate k<lastTurn k)%nat -> (2*(8*k+64)<=rootDate k)%nat -> lin3xs4_stop.StopOK (S n0) z (S (lastTurn k)).
Proof.
 intros k Kz Z1 P64 Rt F Ov Cq Big. assert (K:(7<=k)%nat) by (clear - Kz;lia).
 destruct (full_ok k Q K F) as (VQ & W).
 apply (lin3xs8_stop.ok_full_gone n0 z Kz Z1 P64 Rt W Cq Big).
 exact (lin3xf5_kid.over_ok k Q K P64 ltac:(clear - VQ Cq;lia) VQ Ov).
Qed.
