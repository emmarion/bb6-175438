From L3 Require lin3d25_comp lin3d25_window lin3e0_fastphi lin3e23_end lin3e23_seq.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d27_death lin3e35_kap lin3e84_seq lin3e96_ind lin3e137_cnt lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e17_law lin3e197_turn lin3e197_bounds lin3e197_dash lin3e72_ind lin3e69_lci lin3e65_const lin3e121_lev lin3e79_room lin3e22_chk lin3e76_gap lin3e74_c0 lin3e91_irr lin3e48_abse lin3e72_join lin3e112_cls lin3e69_seq lin3e56_memo lin3e74_run lin3e74_cyc lin3e200_scale lin3e112_join.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sum_bound q : Z.of_N (sumN (dtsN q)) <= 3 * 4^Z.of_nat q.
Proof.
 induction q;[cbn;lia|]. cbn [dtsN sumN]. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (lin3e17_law.LpN_Z q) as H.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in H |- * by lia. lia.
Qed.
Lemma upper t q e b : (q=t+2)%nat -> b>=0 ->
 absI (e-b) (dtsN q) <= 16 * 4^Z.of_nat t * e + 32 * 4^Z.of_nat t.
Proof.
 intros Q B. rewrite absI_aff,dtsN_length. pose proof (absI_dts q) as D.
 pose proof (Z.pow_nonneg 16 (Z.of_nat q) ltac:(lia)).
 pose proof (Z.mul_nonneg_nonneg (4^Z.of_nat q) b (Z.pow_nonneg 4 (Z.of_nat q) ltac:(lia)) ltac:(lia)).
 assert (E:4^Z.of_nat q=16*4^Z.of_nat t).
 { rewrite Q,Nat2Z.inj_add,Z.pow_add_r by lia. rewrite Z.mul_comm. reflexivity. }
 rewrite E in *. rewrite Z.mul_sub_distr_l. lia.
Qed.
Definition base n := 4^Z.of_nat (lp (seqL (S n))).
Lemma facts n :
 let t := lp (seqL (S n)) in let x := base n in
 1000000<=x /\ 3*Z.of_nat t+1<=x /\
 P0K (S (S n)+2)=(2*t+3)%nat /\ S (qE n)=(t+2)%nat.
Proof.
 intros t x. destruct (memo_seq_closed (S n)) as (_ & A & B & _).
 split; [apply (P4_big (S (S n)) (seqL (S n)) ltac:(lia) A B)|].
 split;[apply lin3e137_cnt.pow4_lin|].
 split;[apply (P0K_real (S (S n)) (seqL (S n)) ltac:(lia) A B)|unfold t;rewrite lp_S;lia].
Qed.
Lemma square t : 16^Z.of_nat t = 4^Z.of_nat t * 4^Z.of_nat t.
Proof. now rewrite <- Z.pow_mul_l. Qed.
Lemma narrow n b :
 let t := lp (seqL (S n)) in let q:=S (qE n) in let x:=base n in
 Z.of_N (b-4)+4^Z.of_nat q+16^Z.of_nat t <= EvEK t (lin3e23_end.x0N (S (S n)+2)) ->
 100*(x*x) <= gDeath (S (S n)) (seqL (S n)) b (dtsN q) <= 80000*(x*x)*x.
Proof.
 intros t q x H.
 set (m:=S (S n)). set (l:=seqL (S n)). set (p:=P0K (m+2)).
 assert (M:(1<=m)%nat) by (unfold m;lia).
 pose proof (memo_seq_closed (S n)) as R.
 pose proof (na_seq (S n)) as N.
 destruct (facts n) as (X & L & P & Q). fold m in P. fold q t p x in X,L,P,Q.
 pose proof (absI_big m l M R b q ltac:(lia) H) as U.
 destruct (EV0_bd m l M R N) as [_ F].
 pose proof (EV0_15 m l M R N) as E.
 destruct R as (_ & A & B & _).
 pose proof (lev_pa m l M A B) as T.
 fold l in t. fold t in E,U,T,F.
 rewrite (square t) in E,U,H. unfold base in x; fold l t in x;fold x in E,U,H,F.
 set (e:=EvEK t (lin3e23_end.x0N (m+2))) in *.
 pose proof (upper t q e (Z.of_N (b-4)) Q ltac:(lia)) as V. fold x in V.
 pose proof (sum_bound q) as D.
 assert (Y:4^Z.of_nat q=16*x).
 { rewrite Q,Nat2Z.inj_add,Z.pow_add_r by lia. rewrite Z.mul_comm. reflexivity. }
 rewrite Y in D,H.
 pose proof (LpN_Z t) as I. rewrite Nat2Z.inj_succ,Z.pow_succ_r in I by lia. fold x in I.
 pose proof (KdU_bnd p ltac:(rewrite P;lia)) as J.
 pose proof (LpN_Z p) as K.
 replace (Z.of_nat (S p)) with (4+(Z.of_nat t+Z.of_nat t)) in K by lia.
 rewrite !Z.pow_add_r in K by lia. change (4^4) with 256 in K. fold x in K.
 pose proof (Kd_nonneg p) as W.
 assert (O:0<=lin3d25_comp.Uout p).
 { rewrite <- lin3d25_window.UoN_eq. unfold lin3d25_window.UoN. lia. }
 apply (sandwich (Z.of_nat t) (aL m) x e (EvEK t (lin3e23_seq.xqN (m+2) 0))
    (Z.of_N b) (absI (e-Z.of_N (b-4)) (dtsN q)) (Z.of_N (sumN (dtsN q)))
    (Z.of_N (LpN t)) (Kd p+lin3d25_comp.Uout p)); try assumption.
 all: try (clear - J K;lia).
 all: try (clear - L;lia).
 all: try (clear - W O;lia).
 all: try (clear - D;lia).
 all: try (clear;unfold aL; lia).
 - fold m e in H. clear - H X. assert (0<=x*x) by (apply Z.mul_nonneg_nonneg;lia). lia.
 - unfold gDeath,Fb1I,LN_. rewrite dtsN_length. fold t p e m l. clear - Q. lia.
Qed.
Theorem short_irr n Fb1 G gd :
 Nat.even n = false ->
 let p:=P0K (S (S n)+2) in let x:=base n in
 permit p G ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n Fb1)) (dtsN (S (qE n))) ->
 (12*wide p<=gd)%nat /\ Z.of_nat gd+100*x<afterE p G.
Proof.
 intros E p x H B.
 destruct (facts n) as (X & L & P & Q). fold x p in X,L,P.
 destruct (eb_far n Fb1 E) as (_ & _ & _ & F).
 destruct (narrow n (Fb0of n (aEBN n Fb1)) F) as [D U]. fold x in D,U.
 rewrite <- B in D,U. clear B F Q.
 split.
 - unfold wide. pose proof (Z.mul_le_mono_nonneg_r 1 x x ltac:(lia) ltac:(lia)). lia.
 - destruct (shrink_info p G H) as (_ & R & I).
   assert (A:4^Z.of_nat (p-1)=16*(x*x)).
   { replace (p-1)%nat with (2+(lp (seqL (S n))+lp (seqL (S n))))%nat by lia.
     rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. reflexivity. }
   rewrite A,R in I. fold (afterI p G) in I.
   pose proof (absI_dts (p-1)) as J. rewrite square,A in J.
   apply Z.le_lt_trans with (80000*(x*x)*x+100*x);[lia|].
   apply (wide_scale x (afterI p G) _ (absI 0 (dtsN (p-1))) X ltac:(lia) J).
   unfold afterE. rewrite absI_aff,dtsN_length,A. reflexivity.
Qed.
