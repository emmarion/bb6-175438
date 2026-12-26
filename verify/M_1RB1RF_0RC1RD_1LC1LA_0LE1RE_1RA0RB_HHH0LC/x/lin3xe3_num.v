(* lin3xe3_num: the size facts of the LEAN2 contact, P a variable.  Band 8.63 X <= x <= 8.656 X (X = 4^P): the lean contact stands at scale P-1,
   its room 6 L_P is overrun by o, and o falls in the window of contact level P-3 (depth 2). *)
From L3 Require lin3d16_comp lin3d14_kappa lin3e112_cls lin3e38_lvk lin3e35_cst lin3e525_tick lin3e0_fastphi lin3s6_kd lin3m2_rcfg lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3e9_unit lin3e35_kap lin3e35_hcr lin3e108_end lin3e227_upper lin3e15_ucls lin3e15_cross.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition overrun (P:nat) (x:Z) : Z := 4*(tollL P-x)+12-Z.of_N (lin3e525_tick.sixGap P).
Lemma six_val P : Z.of_N (lin3e525_tick.sixGap P)=6*Z.of_N (LpN P).
Proof. unfold lin3e525_tick.sixGap. rewrite lin3e0_fastphi.LpF_eq. lia. Qed.
Lemma toll_U P : tollL P=UKg P. Proof. symmetry. exact (UKg_C P). Qed.
Lemma thr_small K : 0<=lin3d16_comp.Tthr K<=6*Z.of_nat K+2.
Proof. unfold lin3d16_comp.Tthr,lin3d14_kappa.e. pose proof (lin3e112_cls.SW_le K) as A. lia. Qed.
Lemma Kd_val K : (1<=K)%nat -> Kd K=2*Z.of_N (LpN K)-2*Z.of_nat K+2-Z.of_N (kapG 1 K).
Proof. intro H. rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq. exact (lin3e35_cst.KdC_gen K H). Qed.
Lemma kap_small K : 0<=Z.of_N (lin3e9_inv.kap K)<=3*Z.of_nat K.
Proof. rewrite kap_kapG. pose proof (lin3e35_cst.kapG_le 3 K). lia. Qed.
Section Band.
Variables (P:nat) (x:Z).
Hypothesis Big : (976<=P)%nat.
Local Notation X := (4^Z.of_nat P).
Hypothesis Lo : 863*X<=100*x.
Hypothesis Hi : 1000*x<=8656*X.
Local Notation D := (tollL P-x).
Local Notation o := (overrun P x).
Lemma scales : exists w, X=64*w /\ 1000000*Z.of_nat P<=w /\ 3*Z.of_N (LpN P)+1=256*w /\ 3*Z.of_N (LpN (P-1))+1=64*w /\ 3*Z.of_N (LpN (P-3))+1=4*w.
Proof.
 exists (4^Z.of_nat (P-3)).
 pose proof (pow4_L P) as A. pose proof (pow4_L (P-1)) as B. pose proof (pow4_L (P-3)) as C.
 replace (Z.of_nat (S P)) with (4+Z.of_nat (P-3)) in A by lia. replace (Z.of_nat (S (P-1))) with (3+Z.of_nat (P-3)) in B by lia.
 replace (Z.of_nat (S (P-3))) with (1+Z.of_nat (P-3)) in C by lia. replace (Z.of_nat P) with (3+Z.of_nat (P-3)) at 1 by lia.
 rewrite Z.pow_add_r in A,B,C |- * by lia. change (4^4) with 256 in A. change (4^3) with 64 in B |- *. change (4^1) with 4 in C.
 split;[reflexivity|]. split;[|lia].
 replace (Z.of_nat (P-3)) with (12+Z.of_nat (P-15)) by lia. rewrite Z.pow_add_r by lia. change (4^12) with 16777216.
 pose proof (lin3e38_lvk.p4_lin (P-15) ltac:(lia)). lia.
Qed.
Theorem band_facts :
 AP P<x<tollL P /\ 4096<=6*Z.of_N (LpN P) /\ 0<=3*D+14 /\
 (9*Z.of_nat (P-1)+111<=x-tollL P+tollL (P-1) /\ 0<=AP (P-1)-(x-tollL P+tollL (P-1)-3)+4<2*4^Z.of_nat (S (P-1))) /\
 Kd (P-3)+lin3d16_comp.Tthr (P-3)<=o /\ o<=UKg (P-3) /\ 0<=6*Z.of_N (LpN (P-1))-4*o+12.
Proof.
 destruct scales as (w & EX & Pw & L0 & L1 & L3).
 pose proof (UKg_gen P ltac:(lia)) as U0. pose proof (UKg_gen (P-1) ltac:(lia)) as U1. pose proof (UKg_gen (P-3) ltac:(lia)) as U3.
 pose proof (AP_UKg P ltac:(lia)) as A0. pose proof (AP_UKg (P-1) ltac:(lia)) as A1.
 pose proof (kap_small P) as K0. pose proof (kap_small (P-1)) as K1. pose proof (kap_small (P-3)) as K3.
 pose proof (Kd_val (P-3) ltac:(lia)) as Kv. pose proof (thr_small (P-3)) as T. pose proof (lin3e35_cst.kapG_le 1 (P-3)) as G.
 pose proof (pow4_L (P-1)) as Q. unfold overrun. rewrite six_val,!toll_U.
 rewrite EX in Lo,Hi. repeat split;lia.
Qed.
End Band.
