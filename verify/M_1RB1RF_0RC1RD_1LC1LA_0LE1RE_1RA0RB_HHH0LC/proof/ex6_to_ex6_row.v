(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c7_to_e531_head e15_to_e17_bval e225_to_e226_exit e22_to_e57_ev e237_to_xx0_contact e270_land_to_land e270_to_e615_leaf
 e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e424_to_e580_sound e481_to_e597_fixed
 e482_to_e575_prices e508_to_e510_size e516_to_e581_gate e9_to_e16_pi h17_to_x17_mark.
From L3 Require lin3e516_digit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3ex6_row.
Import Zpow_facts lin3k_phi lin3e23_seq lin3e35_kap lin3e35_hcr lin3e9_unit lin3b1_jump lin3s7_blk lin3e93_sweep lin3e41_tow lin3e9_inv
 lin3e27_geo lin3e38_sz lin3e15_ucls lin3e39_ncfz lin3h32_line lin3e229_hit lin3e267_law Znumtheory lin3ex6_clear lin3e40_reg lin3e580_sound
 lin3e581_range lin3e581_paid lin3r20_jumpc lin3e15_cross lin3e40_w3 lin3e40_x lin3e40_w4 lin3e38_lvl lin3e39_inst lin3e508_dist lin3e267_class lin3e269_low
 lin3e269_middle lin3e269_high lin3e270_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation residue := lin3e267_law.residue.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Opaque kapT lamT.
Definition waved ka i h M B := (mZ h | M+(lamT (S i)-1)*wave ka B).
Local Opaque PL AP target mZ LpN.
Lemma class_of ka i h B M v : (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> waved ka i h M B -> vL (lamT (S i)) (kapT ka (S i)) v=M ->
 (v+wave ka B) mod mZ h=residue ka h i.
Proof.
 intros K J W E. apply (proj1 (lin3e516_digit.tower_class ka (S i) h _ K J)).
 replace (vL (lamT (S i)) (kapT ka (S i)) (v+wave ka B)) with (M+(lamT (S i)-1)*wave ka B)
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
Hypothesis K : (4<=ka)%nat.
Hypothesis F : usable ka i h B.
Let P := sizeAt ka i.
Lemma h_big : (2*S h<=PbK ka)%nat /\ (h<=PL ka 2)%nat /\ (2*h+h+2<=P)%nat /\ (6<=h)%nat.
Proof.
 destruct F as [[L U] _]. pose proof (sizes_grow ka i) as G.
 pose proof (P3_u ka ltac:(lia)) as U3. pose proof (lK_Z ka ltac:(lia)) as Lk.
 unfold childH,span in L. unfold P,sizeAt,PbK,P0K in *. lia.
Qed.
Lemma wave_pos : 0<=wave ka B.
Proof.
 destruct F as [_ [[_ ->]|(t & r & _ & _ & _ & B1 & _)]];unfold wave.
 - lia.
 - pose proof (quad_pos ka). apply Z.mul_nonneg_nonneg;lia.
Qed.
Lemma wave_div n : (n<=12)%nat -> (p4 n | wave ka B).
Proof.
 intro N. destruct F as [_ [[_ ->]|(t & r & _ & _ & Tr & _ & D & _)]];unfold wave.
 - rewrite Z.mul_0_r. apply Z.divide_0_r.
 - apply Z.divide_mul_r. apply (Z.divide_trans _ (p4 t));[|exact D].
   apply p4_div. lia.
Qed.
Lemma read_clear a d g j : read_at i a d g -> (1<=j<=h)%nat ->
 clearance (a*target ka i+d+g*wave ka B) j.
Proof.
 intros W J. pose proof (all_clear ka i a d g j ltac:(lia) W) as C.
 destruct F as [_ [[H ->]|(t & r & H & T & U)]].
 - unfold wave. rewrite !Z.mul_0_r,Z.add_0_r. apply C. unfold childH,span in H. lia.
 - destruct (le_dec (S j) t).
   + apply shift_clearance;[apply C;lia|]. destruct U as (_ & _ & D & _).
     unfold wave. rewrite mZ_p4. apply Z.divide_mul_r,Z.divide_mul_r.
     eapply Z.divide_trans;[apply p4_div|exact D]. lia.
   + destruct (read_offsets i a d g W) as [A G].
     exact (far_clear ka i t r B a d g j ltac:(lia) T U A G ltac:(lia) ltac:(lia)).
Qed.
Lemma h_size : 4*(8*Z.of_nat P+11)<=p4 h.
Proof.
 pose proof (in_range ka i ltac:(lia)) as (_ & A & _). rewrite powZ_p4 in A. fold P in A.
 pose proof (quad_le (S (span ka i)) h (proj1 (proj1 F))) as Q. rewrite quad_step in Q. lia.
Qed.
Lemma target_pos : 24<=target ka i.
Proof. exact (proj1 (proj2 (proj2 (in_range ka i ltac:(lia))))). Qed.
Lemma amount_size : 64*(target ka i+wave ka B)+320<=p4 (S h).
Proof.
 destruct F as [_ [[-> ->]|(t & r & H & TK & Fit)]].
 { pose proof (in_range ka i ltac:(lia)) as (_ & _ & _ & T). rewrite powZ_p4 in T.
   unfold childH,wave. rewrite !quad_step. lia. }
 pose proof (target_value ka i ltac:(lia)) as TV. change (powZ 4 ka) with (4^Z.of_nat ka) in TV. rewrite <-p4_eq in TV.
 destruct Fit as (Tr & B1 & _ & Br & Rt & It).
 replace (S h) with (ka+r)%nat by lia. rewrite quad_plus. pose proof (quad_le t r ltac:(lia)) as Q.
 pose proof (ten_pos i) as T1. set (tau:=powZ 10 i) in *. unfold wave.
 pose proof (quad_pos ka) as A. set (a:=p4 ka) in *.
 assert (X1:a*(524288*tau+524288*B)<=a*p4 r) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X2:tau<=a*tau) by (pose proof (Z.mul_le_mono_nonneg_r 1 a tau ltac:(lia) ltac:(lia));lia).
 assert (X3:B<=a*B) by (pose proof (Z.mul_le_mono_nonneg_r 1 a B ltac:(lia) ltac:(lia));lia).
 replace (tau*(19200*a+3880)) with (19200*(a*tau)+3880*tau) in TV by ring.
 replace (a*(524288*tau+524288*B)) with (524288*(a*tau)+524288*(a*B)) in X1 by ring.
 replace ((87+30*a)*B) with (87*B+30*(a*B)) by ring. lia.
Qed.
Lemma bill_own y : Z.of_N y=5*target ka i+19+wave ka B -> allGate (childN ka i) h h 0 y=true.
Proof.
 intro E. destruct h_big as (_ & _ & H3 & H5).
 pose proof h_size as S1. pose proof amount_size as S2.
 pose proof target_pos as T0. pose proof wave_pos as W0.
 pose proof (bill_lower ka i ltac:(lia)) as BL. unfold bill in BL.
 assert (Nn:childN ka i=(2*P+4)%nat) by (unfold childN;unfold P;lia).
 apply (lin3e581_gate.shifted_gate ka i y h (wave ka B) ltac:(lia) E (wave_div 3 ltac:(lia))).
 - rewrite Nn. lia.
 - rewrite Nn. lia.
 - apply N2Z.inj_le. rewrite radix_Z,Nn. lia.
 - lia.
 - apply N2Z.inj_lt. rewrite radix_Z. lia.
 - exact read_clear.
Qed.
Theorem own_hit B1 B2 Mb Mc b c d : B=B1+4*B2 ->
 waved ka i h Mb B1 -> waved ka i h Mc B2 ->
 vL (lamT (S i)) (kapT ka (S i)) b=Mb -> vL (lamT (S i)) (kapT ka (S i)) c=Mc ->
 0<=hitY P b c d -> accepts P (hitY P b c d).
Proof.
 intros Sum Wb Wc Eb Ec Y0. destruct h_big as (H1 & H2 & _).
 pose proof (class_of ka i h B1 Mb b ltac:(lia) H1 Wb Eb) as Hb.
 pose proof (class_of ka i h B2 Mc c ltac:(lia) H1 Wc Ec) as Hc.
 set (y:=Z.to_N (5*target ka i+19+wave ka B)). pose proof target_pos as T0. pose proof wave_pos as W0.
 assert (E:Z.of_N y=5*target ka i+19+wave ka B) by (unfold y;rewrite Z2N.id;lia).
 pose proof amount_size as S2.
 exists h,h,0%nat.
 assert (R:(Z.to_N (hitY P b c d) mod 4^N.of_nat (S h)=y)%N).
 { apply (lin3e531_accept.mod_price _ y h Y0);[|apply N2Z.inj_lt;rewrite radix_Z,E;lia].
   (* Translating b and d together preserves d-b.  The two low charges
      leave exactly one wave at the combined weight B. *)
   pose proof (lin3e272_residue.hit_mod_target P (mZ h) _ _ (d+wave ka B1) _ _
    (regPL ka _ ltac:(lia)) (mZ_pos h) (window_multiple ka h i ltac:(lia) H2)
    (small_residue ka h i ltac:(lia) H1 H2) Hb Hc) as HB.
   replace (hitY P b c d) with (hitY P (b+wave ka B1) (c+wave ka B2) (d+wave ka B1)+wave ka B)
    by (rewrite Sum;unfold hitY,wave;ring).
   rewrite Z.add_mod,HB,<-Z.add_mod,E by (pose proof (mZ_pos h);lia). reflexivity. }
 rewrite R. exact (bill_own y E).
Qed.
Theorem own_okG M v :
 waved ka i h M B -> vL (lamT (S i)) (kapT ka (S i)) v=M ->
 let e:=descriptor ka i in dlo e<=v<=dM e -> okG e v.
Proof.
 intros W E e Bd. set (cl:=classAt i). destruct h_big as (H1 & H2 & H3 & H5).
 set (c:=v mod mZ h). set (X:=Z.to_N (target ka i+wave ka B)).
 pose proof target_pos as T0. pose proof wave_pos as W0.
 assert (EX:Z.of_N X=target ka i+wave ka B) by (unfold X;rewrite Z2N.id;lia).
 assert (HD:windows ka i cl h c).
 { apply (lin3e270_complete.paired_windows ka i cl h c (wave ka B) X ltac:(lia)
     H1 H2 ltac:(lia) eq_refl (wave_div 5 ltac:(lia))).
   - unfold c. rewrite Z.add_mod_idemp_l by (pose proof (mZ_pos h);lia).
     exact (class_of ka i h B M v ltac:(lia) H1 W E).
   - exact EX.
   - pose proof h_size as S1. pose proof amount_size as S2. rewrite quad_step in S2.
     unfold room. rewrite powZ_p4. fold P. lia.
   - intros j J. rewrite <- (Z.mul_1_l (target ka i)), <- (Z.mul_1_l (wave ka B)).
     apply (read_clear 1 _ 1 j);[left;auto|exact J]. }
 split;[exact Bd|].
 pose proof (valid_window ka i cl h c ltac:(lia)
    ltac:(unfold cl;destruct i as [|[|[|j]]];cbn;auto) HD) as L. cbv zeta in L.
 exact (lin3e522_pattern.class_tests P v L Bd eq_refl).
Qed.
End Own.
End lin3ex6_row.
