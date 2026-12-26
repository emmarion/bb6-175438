From L3 Require lin3e27_geo lin3e304_drift lin3e304_many lin3e304_prefix lin3e304_scan lin3e305_allow lin3e305_rate lin3e305_room lin3e305_transfer lin3e305_weight lin3e39_inst lin3e40_w4.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e304_many lin3e305_room lin3e304_drift lin3e305_rate lin3e305_weight lin3e304_prefix lin3e305_transfer lin3e304_scan lin3e305_allow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT row_scale threshold depth_unit.
Lemma row_fits ka i N t V E :
 (3<=ka)%nat -> 0<=V ->
 4+2*Z.of_nat N+152*depth_unit i*Z.of_nat t<=E ->
 2^E*V<=row_scale ka i ->
 drift (lamT i) (threshold ka i) V N t.
Proof.
 intros K H B W. pose proof (threshold_room ka i K) as T.
 pose proof (scale_pos ka i). pose proof (depth_pos i).
 set (p:=2*Z.of_nat N) in *. set (q:=152*depth_unit i*Z.of_nat t) in *.
 assert (P:0<=p) by (unfold p;lia). assert (Q:0<=q) by (unfold q;nia).
 assert (Y:2^p*2^q*V<threshold ka i).
 { assert (G:2^4*(2^p*2^q*V)<=row_scale ka i).
   { rewrite !Z.mul_assoc,<-!Z.pow_add_r by lia.
     eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact H|apply Z.pow_le_mono_r;lia]. }
   change (2^4) with 16 in G. lia. }
 unfold drift. pose proof (lamT_ge i) as D. set (l:=lamT i) in *.
 eapply Z.le_lt_trans with ((2^p*l^Z.of_nat N)*2^q*V).
 - apply Z.mul_le_mono_nonneg_r;[exact H|].
   apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;unfold muL;lia.
   + exact (mu_growth l N D).
   + apply Z.pow_nonneg;pose proof (lamNext_ge l D);lia.
   + exact (period_rate i t).
 - replace (2^p*l^Z.of_nat N*2^q*V) with (l^Z.of_nat N*(2^p*2^q*V)) by ring.
   eapply Z.lt_le_trans;[apply Z.mul_lt_mono_pos_l;[apply Z.pow_pos_nonneg;lia|exact Y]|].
   apply Z.mul_le_mono_nonneg_r;[lia|apply Z.pow_le_mono_r;lia].
Qed.
Local Opaque allowance lin3e302_rise.upward.
Theorem scan_fits ka A b J i n V :
 (3<=ka)%nat -> 0<=V -> 2^allowance A b J i n*V<=row_scale ka i ->
 scan ka A b J i n V.
Proof.
 intro K. revert i V. induction n as [|n IH];intros i V B H.
 - exact (row_fits _ _ _ _ _ _ K B (allowance_local A b J i 0) H).
 - split.
   + exact (row_fits _ _ _ _ _ _ K B (allowance_local A b J i (S n)) H).
   + apply IH;[apply weight_nonneg;[apply lamT_ge|exact B]|].
     eapply transfer_step;[apply markers_nonzero|exact B|apply allowance_pos|apply allowance_step|exact H].
Qed.
