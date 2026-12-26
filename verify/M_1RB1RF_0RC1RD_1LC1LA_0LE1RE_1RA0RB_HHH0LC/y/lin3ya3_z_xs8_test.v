(* lin3ya3_z_xs8_test: lin3xs8_test over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3y03_num lin3ya0_z_y03_num.
From L3 Require lin3xs8_band lin3e699_pin.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e309_factors lin3e546_gate lin3e547_product lin3e555_order lin3e671_law lin3e697_power lin3e696_last lin3e695_law lin3e259_index lin3e92_crossz.
From L3 Require Import lin3i04_start lin3e699_guard lin3e547_product lin3i20_start lin3i23_num lin3e695_law.
From L3 Require Import lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xs8_test.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate Z.pow.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn pK P0K Yq.
Local Notation measured := lin3e699_pin.measured.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Definition fullT (k:nat) (Q:Z) : bool := (1<=?Q) &&& lin3ya0_z_y03_num.ltT k Q (75*(1021*256*1021)) 11 &&& lin3ya0_z_y03_num.geT k Q (160*(1021*256*1021)) 1.
Theorem full_ok k Q : (7<=k)%nat -> fullT k Q=true -> Z.of_nat (lastTurn k)=Q /\ lin3xs8_band.fullFour k (lastTurn k).
Proof.
 intros K H. unfold fullT in H. apply lin3y03_num.both in H. destruct H as (H & B). apply lin3y03_num.both in H. destruct H as (Q1 & A). apply Z.leb_le in Q1.
 assert (X:0<=pK k) by (rewrite lin3y03_num.scale_ok;exact (lin3y03_num.scale_nn k)).
 pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl X) as W. pose proof (lin3y03_num.meas_pos k Q) as P. pose proof (lin3y03_num.q_val Q Q1) as V.
 apply (lin3ya0_z_y03_num.lt_ok k Q K Q1) in A;[|discriminate|discriminate].
 apply (lin3ya0_z_y03_num.ge_ok k Q K Q1) in B;[|discriminate|discriminate].
 assert (W':lin3xs8_band.fullFour k (Z.to_nat Q)) by (unfold lin3xs8_band.fullFour;cbv zeta;clear - A B;lia).
 pose proof (lin3xs8_band.full_date k _ K W') as E. rewrite E. split;[exact V|exact W'].
Qed.
End WidthS.
