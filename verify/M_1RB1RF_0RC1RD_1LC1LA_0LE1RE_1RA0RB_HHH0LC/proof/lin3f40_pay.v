From L3 Require Import e136_to_e608_balance e111_conv_to_int e112_to_e216_room e121_to_e202_path e122_to_i44_rear e134_to_i06_rear e15_to_e17_bval e17_to_e54_endl
 e22_to_e57_ev e25_to_e67_next e51_to_z07_low e52_to_e52_e2 e56_to_e84_odd e59_to_f07_parent e61_to_e112_gap e74_to_e91_irr e74_to_e96_ind
 f10_to_f10_stage.
From L3 Require lin3e82_word.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require lin3e93_sweep lin3k_phi lin3b1_jump.
Import lin3f07_class lin3f07_parent lin3e714_reserve lin3f10_guard lin3e121_ind lin3e121_c0 lin3e91_irr lin3e112_cls lin3f02_child lin3e101_hand lin3e22_fam
 lin3e17_val lin3e93_sweep lin3e136_fs lin3k_phi lin3e48_abse lin3b1_jump.
Import ListNotations.
Local Open Scope Z_scope.
Notation p4 := lin3e93_sweep.p4.
Lemma p4z n : p4 n=4^Z.of_nat n.
Proof. apply lin3e93_sweep.p4_eq. Qed.
Lemma p4_sum a b : p4 (a+b)=p4 a*p4 b.
Proof. rewrite !p4z,Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma p4_gt n : 0<p4 n.
Proof. rewrite p4z. apply Z.pow_pos_nonneg;lia. Qed.
Lemma p4_next n : p4 (S n)=4*p4 n.
Proof. rewrite !p4z,Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma p4_split a b : (a<=b)%nat -> p4 b=p4 a*p4 (b-a).
Proof. intro H. rewrite <-p4_sum. f_equal. lia. Qed.
Lemma p4_15 : p4 15=1073741824.
Proof. rewrite p4z. reflexivity. Qed.
Lemma p4_lin n : (5<=n)%nat -> 8*Z.of_nat n+208<=p4 n.
Proof.
 induction n as [|n IH];[lia|]. intro H.
 destruct (Nat.eq_dec n 4) as [->|N];[rewrite p4z;cbn;lia|].
 rewrite p4_next. specialize (IH ltac:(lia)). lia.
Qed.
Lemma p4_id n : Z.of_nat n<p4 n.
Proof.
 induction n as [|n IH];[rewrite p4z;cbn;lia|]. rewrite p4_next. pose proof (p4_gt n). lia.
Qed.
Lemma Lp_p4 q : 3*Z.of_nat (Lp q)+1=p4 (S q).
Proof.
 induction q as [|q IH];[rewrite p4z;reflexivity|].
 cbn [Lp]. rewrite (p4_next (S q)). lia.
Qed.
Lemma Lp_p4a q : 3*Z.of_nat (Lp q)+1=4*p4 q.
Proof. rewrite Lp_p4. apply p4_next. Qed.
Lemma Lp_p4b q : 3*Z.of_nat (Lp (S q))+1=16*p4 q.
Proof. rewrite Lp_p4,!p4_next. lia. Qed.
Lemma margin_endpoints r X k h q b st :
 rOK r -> 0<=X -> (32<=q)%nat -> lin3e714_reserve.margin r X k h q b st ->
 endOK st /\ 2*p4 (q-15)<=endGap st+4*Z.of_nat q+6+Z.of_nat (tlen (kT k)).
Proof.
 intros R HX Q F. destruct (lin3xs6_rel.margin_window r X k h q b st (proj1 R) HX F)
   as (Hd & I & -> & _ & H & _ & Pay).
 pose proof (p4_split 15 q ltac:(lia)) as Eq. rewrite p4_15 in Eq.
 pose proof (p4_lin (q-15) ltac:(lia)) as L.
 pose proof (lin3xs6_rel.keep_nn k X HX). pose proof (p4_next q).
 destruct Hd as [|d [|a ds]];[|destruct d as [|[|d]]|];try discriminate.
 all: cbn [lin3e82_word.hv] in Pay;destruct k;cbn [endGap endOK lin3e136_frz.freeze_count isV];unfold lin3e136_gap.tofs;lia.
Qed.
Lemma EvE_upper p x : EvEOf p x<=530*16^Z.of_nat p.
Proof.
 unfold EvEOf.
 apply Z.div_le_upper_bound;[lia|]. nia.
Qed.
Lemma abs0_upper q : absI 0 (dtsN q)<=2*4^Z.of_nat q.
Proof.
 pose proof (absI_dts q) as H.
 lia.
Qed.
Theorem c0cost_upper p q x Fb :
 c0cost p q x Fb<=16*4^Z.of_nat q*(530*16^Z.of_nat p+2)+5*Z.of_nat (2*p+4+q+2)+20.
Proof.
 pose proof (c0cost_bnd p q x Fb) as H. cbv zeta in H. destruct H as [_ H].
 rewrite absI_aff,dtsN_length in H.
 pose proof (abs0_upper q) as H0. pose proof (EvE_upper p x) as HE.
 assert (HI:4^Z.of_nat q*(EvEOf p x-Z.of_N (Fb-4))<=4^Z.of_nat q*(530*16^Z.of_nat p))
   by (apply Z.mul_le_mono_nonneg_l;lia).
 lia.
Qed.
Theorem costL_upper m : Nat.even m=false -> costL m<=p4 (3*qE m+6).
Proof.
 intro Em.
 set (p:=lin3e56_memo.lp (lin3e72_ind.seqL (S m))).
 assert (Ep:p=(qE m-1)%nat) by (unfold p;rewrite lin3e84_seq.lp_S;lia).
 match goal with |- c0cost ?p0 ?q0 ?x0 ?F0<=_ => pose proof (c0cost_upper p0 q0 x0 F0) as H end.
 fold p in H.
 replace (S (qE m)) with (p+2)%nat in H by lia.
 replace (3*qE m+6)%nat with (p+(p+(p+9)))%nat by lia.
 rewrite !p4_sum. rewrite (p4z 9). change (4^Z.of_nat 9) with 262144.
 rewrite (Nat2Z.inj_add p 2),Z.pow_add_r in H by lia. change (4^Z.of_nat 2) with 16 in H.
 replace (16^Z.of_nat p) with (4^Z.of_nat p*4^Z.of_nat p) in H
   by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite <-p4z in H. pose proof (p4_id p) as Hp.
 set (a:=p4 p) in *.
 assert (H2:a<=a*a) by nia. assert (H3:a*a<=a*(a*a)) by nia.
 replace (S (qE m)) with (p+2)%nat by lia.
 eapply Z.le_trans;[exact H|]. clear H.
 assert (E1:16*(a*16)*(530*(a*a)+2)=135680*(a*(a*a))+512*a) by ring.
 assert (E2:a*(a*(a*262144))=262144*(a*(a*a))) by ring.
 rewrite E1,E2. lia.
Qed.
Theorem kEB_lower m t g R c :
 Nat.even m=false -> atChild m t g R c -> -6*Z.of_nat (Lp (S (qE m)))<=kEB m.
Proof.
 intros Em (s' & np & B1 & B2 & B4 & B5 & HRp & _).
 destruct (parent_law (qE m) s' ltac:(lia) ltac:(lia) B4) as (_ & _ & _ & _ & _ & _ & sp & Hsp & Esp & EP).
 pose proof (eb_cells m s' sp Em B1 B2 B4 Esp EP) as Ek. lia.
Qed.
Lemma tlen_kT k : (tlen (kT k)<=16)%nat.
Proof. destruct k;vm_compute;lia. Qed.
Theorem margin_pays m t g R c (len:nat) st r X k h q b (res:nat) :
 Nat.even m=false -> atChild m t g R c ->
 rOK r -> 0<=X -> lin3e714_reserve.margin r X k h q b st ->
 (3*qE m+24<=q)%nat -> (res+21<=q)%nat ->
 endOK st /\ costL m<=ggR m len st /\
 1024*p4 res<=ggR m len st-costL m.
Proof.
 intros Em HA Hr HX HM Hq Hres.
 destruct (margin_endpoints r X k h q b st Hr HX ltac:(lia) HM) as (End & HG).
 split;[exact End|].
 pose proof (costL_upper m Em) as HC.
 pose proof (kEB_lower m t g R c Em HA) as HK.
 pose proof (tlen_kT k) as HT.
 pose proof (Lp_p4a (qE m)) as L1. pose proof (Lp_p4b (qE m)) as L2.
 pose proof (p4_lin (q-15) ltac:(lia)) as HL.
 pose proof (p4_split (3*qE m+6+3) (q-15) ltac:(lia)) as S1. rewrite p4_sum in S1.
 pose proof (p4_split (qE m+4) (q-15) ltac:(lia)) as S2. rewrite p4_sum in S2.
 pose proof (p4_split (res+6) (q-15) ltac:(lia)) as S3. rewrite p4_sum in S3.
 rewrite (p4z 3) in S1. change (4^Z.of_nat 3) with 64 in S1.
 rewrite (p4z 4) in S2. change (4^Z.of_nat 4) with 256 in S2.
 rewrite (p4z 6) in S3. change (4^Z.of_nat 6) with 4096 in S3.
 pose proof (p4_gt (q-15-(3*qE m+6+3))) as G1.
 pose proof (p4_gt (q-15-(qE m+4))) as G2.
 pose proof (p4_gt (q-15-(res+6))) as G3.
 pose proof (p4_gt (3*qE m+6)) as G4. pose proof (p4_gt (qE m)) as G5. pose proof (p4_gt res) as G6.
 set (Y:=p4 (q-15)) in *. set (C:=p4 (3*qE m+6)) in *. set (E:=p4 (qE m)) in *. set (Rr:=p4 res) in *.
 assert (A1:64*C<=Y) by (clear -S1 G1 G4;nia).
 assert (A2:256*E<=Y) by (clear -S2 G2 G5;nia).
 assert (A3:4096*Rr<=Y) by (clear -S3 G3 G6;nia).
 clear S1 S2 S3 G1 G2 G3. unfold ggR. clearbody Y C E Rr. lia.
Qed.
