(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c7_to_e531_head e270_land_to_land e35_to_e702_origin e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow e481_to_e597_fixed
 e508_to_e510_size e516_to_e581_gate e9_to_e16_pi h17_to_x17_mark.
From L3 Require lin3e516_digit.
Unset Lia Cache. Unset Nia Cache.

Module lin3ex6_row.
Import lin3e35_kap lin3e35_hcr lin3e9_unit lin3b1_jump lin3e41_tow lin3e9_inv lin3e27_geo lin3e267_law lin3ex6_clear lin3e581_range lin3e38_lvl
 lin3e39_inst lin3e508_dist lin3e267_class lin3e269_low lin3e269_middle lin3e269_high lin3e270_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation tier := lin3e41_tow.mkLd.
Local Notation residue := lin3e267_law.residue.
Local Opaque kapT lamT.
Definition waved ka i h M B := (mZ h | M+(lamT i-1)*wave ka B).
Local Opaque PL AP target mZ LpN.
Lemma class_of ka i h B M v : (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> waved ka i h M B -> vL (lamT i) (kapT ka i) v=M ->
 (v+wave ka B) mod mZ h=residue ka h i.
Proof.
 intros K J W E. apply (proj1 (lin3e516_digit.tower_class ka i h _ K J)).
 replace (vL (lamT i) (kapT ka i) (v+wave ka B)) with (M+(lamT i-1)*wave ka B)
  by (rewrite <-E;unfold vL;ring). exact W.
Qed.
(* A coefficient that vanishes at the standard width can be represented
   by zero. Larger coefficients choose their width from fits. *)
Definition usable ka i h B :=
 (childH ka i<=h /\ 2*S (h+2)<=P0K ka)%nat /\
 ((h=childH ka i /\ B=0) \/
   exists t r,h=(ka+r-1)%nat /\ (t<=ka)%nat /\ fits i t r B).
Section Own.
Variables ka i h : nat.
Variable B : Z.
Hypothesis K : (3<=ka)%nat.
Hypothesis F : usable ka i h B.
Let P := PL ka (S i).
Lemma h_big : (2*S h<=PbK ka)%nat /\ (h<=PL ka 1)%nat /\ (2*h+h+2<=P)%nat /\ (6<=h)%nat.
Proof.
 destruct F as [[L U] _]. pose proof (sizes_grow ka i) as G.
 pose proof (lin3e38_win.P2_u ka ltac:(lia) : 3*Z.of_nat (PL ka 1)=184*4^Z.of_nat ka-40) as U3. pose proof (lK_Z ka ltac:(lia)) as Lk.
 unfold childH,span in L. unfold P,PbK,P0K in *. lia.
Qed.
Lemma wave_pos : 0<=wave ka B.
Proof.
 destruct F as [_ [[_ ->]|(t & r & _ & _ & _ & B1 & _)]];unfold wave.
 - lia.
 - pose proof (lin3e93_sweep.four_pos ka). apply Z.mul_nonneg_nonneg;lia.
Qed.
Lemma wave_div : (16 | wave ka B).
Proof.
 destruct F as [_ [[_ ->]|(t & r & _ & _ & Tr & _ & D & _)]];unfold wave.
 - rewrite Z.mul_0_r. apply Z.divide_0_r.
 - apply Z.divide_mul_r. apply (Z.divide_trans _ (p4 t));[|exact D].
   apply (p4_div 2). lia.
Qed.
Lemma amount_size : 64*(target ka i+wave ka B)+320<=p4 (S h).
Proof.
 destruct F as [_ [[-> ->]|(t & r & H & TK & Fit)]].
 { pose proof (proj2 (target_bounds ka i ltac:(lia))) as T. rewrite powZ_p4 in T.
   unfold childH,wave. rewrite !lin3e93_sweep.fourS. lia. }
 pose proof (target_value ka i ltac:(lia)) as TV. rewrite powZ_p4 in TV.
 destruct Fit as (Tr & B1 & Dv & Br & Rt & It). pose proof (Z.divide_pos_le (p4 t) B ltac:(lia) Dv) as TB.
 replace (S h) with (ka+r)%nat by lia. rewrite lin3e93_sweep.p4plus. pose proof (quad_le t r ltac:(lia)) as Q.
 pose proof (ten_pos i) as T1. set (tau:=powZ 10 i) in *. unfold wave.
 pose proof (lin3e93_sweep.four_pos ka) as A. set (a:=p4 ka) in *.
 assert (X1:a*(524288*B)+a*(131072*tau)<=a*p4 r) by (rewrite <-Z.mul_add_distr_l;apply Z.mul_le_mono_nonneg_l;lia).
 assert (X2:tau<=a*tau) by (pose proof (Z.mul_le_mono_nonneg_r 1 a tau ltac:(lia) ltac:(lia));lia).
 assert (X3:B<=a*B) by (pose proof (Z.mul_le_mono_nonneg_r 1 a B ltac:(lia) ltac:(lia));lia).
 replace ((87+30*a)*B) with (87*B+30*(a*B)) by ring. lia.
Qed.
(* The window exists for every value of the mass, whatever its size. *)
Theorem own_windows M v :
 waved ka i h M B -> vL (lamT i) (kapT ka i) v=M -> windows ka i h (v mod mZ h).
Proof.
 intros W E. destruct h_big as (H1 & H2 & H3 & H5).
 apply (lin3e270_complete.shifted_window ka i h _ (wave ka B) ltac:(lia) ltac:(lia) wave_div wave_pos).
 - pose proof amount_size as S2. rewrite mZ_p4. pose proof wave_pos. pose proof (proj2 (target_bounds ka i ltac:(lia))). lia.
 - rewrite Z.add_mod_idemp_l by (pose proof (mZ_pos h);lia).
   exact (class_of ka i h B M v ltac:(lia) H1 W E).
Qed.
Theorem own_okG M v :
 waved ka i h M B -> vL (lamT i) (kapT ka i) v=M ->
 let e:=tier ka i in dlo e<=v<=dM e -> okG e v.
Proof.
 intros W E e Bd. split;[exact Bd|].
 pose proof (valid_window ka i h _ ltac:(lia) (own_windows M v W E)) as L. cbv zeta in L.
 exact (lin3e522_pattern.class_tests P v L Bd eq_refl).
Qed.
End Own.
End lin3ex6_row.
