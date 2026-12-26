From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3d25_train lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land lin3e774_tail lin3e35_hcr.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma absorb_one h M n w G Z :
 (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 Land M (aim w G) Z ->
 through h (S M) n Z (6*LpN n-4)%N ->
 through h M (S n) w G.
Proof.
 intros Big K L I H Landed (u & W & Nu & Form & F & Len & Idx & Val & Walk).
 destruct (Land_props _ _ _ Big Landed) as (_ & _ & _ & V).
 exists u,W. split;[exact Nu|]. split;[exact Form|]. split;[exact F|].
 split;[lia|]. split;[exact Idx|].
 cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq. split.
 - cbn [absT]. rewrite Val. f_equal. unfold aim in V. rewrite (scaleS (S M)). lia.
 - intros l c rr. pose proof (LpN_pos n).
   destruct (mark M true w Z G (N.to_nat (6*LpN n)) l c (trainR (map N.to_nat (dtsN n)) rr)
       K L Big I H ltac:(lia) Landed) as (v & Price & Step).
   destruct (Walk l v rr) as (b & Cost & Run).
   exists b. split;[cbn [absQ];lia|].
   replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in Step by lia.
   cbn [map trainR]. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Step) Run).
Qed.
Theorem run_clock p h x :
 good p h x ->
 forall n t M w G, clock p x t n (aim w G) -> M=(S p+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 -2*scale (S n)<=aim w G -> through h M n w G.
Proof.
 intros Good. pose proof (proj1 (proj1 Good)) as Size.
 induction n as [|n IH];intros t M w G C E L K Len I H B.
 - pose proof (proj1 (proj1 (proj2 (proj2 Good))));lia.
 - destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
   + exact (switch_tail _ _ _ _ _ _ _ _ Good C E L K Len I H (conj B Neg)).
   + assert (A:0<=aim w G) by lia.
     destruct (land_before _ _ _ _ _ _ _ Good C E A) as [Z Hit].
     assert (Big:(2<=M)%nat) by lia.
     destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
     pose proof (clock_left _ _ _ _ _ _ (proj1 Good) C A) as Left.
     assert (G6:(10<=6*LpN n)%N).
     { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
     assert (Y:aim Z (6*LpN n-4)=4*aim w G-2*scale (S n)).
     { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
     apply (absorb_one h M n w G Z Big K Len I H Hit).
     refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) ltac:(lia)). rewrite Y. exact (next_clock _ _ _ _ _ C).
Qed.
