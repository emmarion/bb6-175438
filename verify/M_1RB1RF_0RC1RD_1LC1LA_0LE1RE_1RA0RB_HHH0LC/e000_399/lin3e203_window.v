From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e35_kap lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e197_turn lin3e197_bounds lin3e197_dash lin3e72_ind lin3e121_lev lin3e91_irr lin3e112_cls lin3e56_memo lin3e200_size lin3e112_join lin3e201_law lin3e201_apply lin3e48_abse.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_scale x i e z :
 1000000<=x -> 16*(x*x)<=i ->
 15*z=30*(16*(x*x)-1)-8*((16*(x*x))*(16*(x*x))-1) ->
 e=16*(16*(x*x)*i+z)+16 ->
 200000*(x*x)*x+100*x<e.
Proof.
 intros H I Z E.
 assert (L:1000000*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (K:1000000*(x*x)<=x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 assert (M: 16*(x*x)*(16*(x*x)) <= 16*(x*x)*i) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (N:1000000*(x*x*x) <= x*x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 replace (16*(x*x)*(16*(x*x))) with (256*(x*x*x*x)) in M,Z by ring.
 lia.
Qed.
Theorem train_margin n Fb1 G gd :
 Nat.even n = false ->
 let p:=P0K (S (S n)+2) in let x:=base n in
 permit p G ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n Fb1)) (dtsN (S (qE n))) ->
 (12*wide p<=gd)%nat /\ Z.of_nat gd+120000*(x*x)*x+100*x<afterE p G.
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
   apply Z.le_lt_trans with (200000*(x*x)*x+100*x);[lia|].
   apply (train_scale x (afterI p G) _ (absI 0 (dtsN (p-1))) X ltac:(lia) J).
   unfold afterE. rewrite absI_aff,dtsN_length,A. reflexivity.
Qed.
Lemma train_size n :
 let x:=base n in let d:=(front (t0 n)-1)%nat in
 4^Z.of_nat d=4096*(x*x)*x /\
 6*Z.of_nat (Lp d)=32768*(x*x)*x-2 /\
 3*Z.of_nat (t0 n)+1<=x /\ 1000000<=x.
Proof.
 intros x d. destruct (facts n) as (A & L & _).
 assert (M:4^Z.of_nat d=4096*(x*x)*x).
 { replace d with (6+(t0 n+t0 n+t0 n))%nat by (unfold d,front;lia).
   rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
   change (4^Z.of_nat 6) with 4096. unfold x,base,t0. ring. }
 pose proof (lin3k_phi.Lp_Z d) as P. rewrite Nat2Z.inj_succ,Z.pow_succ_r in P by lia.
 split; [exact M|]. split; [lia|exact (conj L A)].
Qed.
