From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_residue lin3e774_switch.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e775_short lin3e775_end lin3e775_bill.
Local Open Scope Z_scope.
Definition post q n v i m g l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) (N.to_nat m)
  (enc (fst (phiFN (FE (q+n+3) tE) i))) (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Definition live n hb w G c v l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) c (reg hb w)
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
Theorem finish_child p h q n T hb Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat -> okG w -> length w=q -> (1<=idx w)%N ->
 (6<=G)%N -> aim w G=Y -> 0<=Y -> complete h n q (Z.to_N Y) ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G+Z.of_nat (hdd hb)= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T hb Y i m /\ forall g l rr,(4100<=g)%N ->
 live n hb w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap K L I D A Pos [CL0 (u & Nu & Form)] B.
 assert (J:aim w G=Z.of_N (Z.to_N Y)) by (rewrite Z2N.id by lia;exact A).
 pose proof (absF_CL n q _ w G (Ev w) ltac:(lia) D J CL0) as Full. rewrite Form in Full.
 set (W:=(u++repCA (h-1))++[pB;pDp;pB]) in *.
 destruct (e17_absorb q w G _ _ _ hb 0inf c 0inf Big K L I Full)
   as (Kw & Len & Iw & V & b & C & _).
 rewrite dtsN_length in Len.
 assert (Cost:Z.of_nat b+Z.of_N (cellsW W)+Z.of_nat (hdd hb)=
    Z.of_N (qK (n-1))-T-2*Z.of_nat q-2).
 { rewrite absQ_G in C by lia. lia. }
 assert (Enough:(62<=N.of_nat b)%N).
 { pose proof (cellsW_le3 W) as U. rewrite Len in U. rewrite absQ_G in C by lia.
   pose proof (qK_ge (n-1)) as F. pose proof (p4_le h (n-1)%nat ltac:(lia)) as R.
   clear -U F R C Size H Cap. lia. }
 destruct (variable_end p h hb u b 4100 0inf 0inf (q+n) (proj1 H) Size Nu Len Cap Enough ltac:(clear;lia))
   as (Nf & Lf & O & _).
 exists (idx (wEof hb (u++repCA (h-1)))),(N.of_nat b+9)%N. split.
 - refine (bill_exact q n T hb Y (u++repCA (h-1)) (N.of_nat b) Nf Lf O _ _).
   + rewrite absT_G in V by lia. unfold aim in A. unfold afterValue,scale. rewrite <-A. exact V.
   + rewrite nat_N_Z. exact Cost.
 - intros g l rr M.
   destruct (e17_absorb q w G _ _ _ hb (ls l [2%nat;Z.to_nat v]) c (Dd *> [S0]^^(N.to_nat g) *> rr)
      Big K L I Full) as (_ & _ & _ & _ & a & Price & Path).
   replace a with b in Path by lia.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (variable_end p h hb u b g (ls l [2%nat;Z.to_nat v]) rr (q+n) (proj1 H) Size Nu Len Cap Enough M)))).
Qed.
