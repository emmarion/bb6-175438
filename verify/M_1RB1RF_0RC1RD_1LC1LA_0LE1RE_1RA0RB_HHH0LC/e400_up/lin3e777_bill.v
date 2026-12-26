From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_switch lin3e774_tail.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e775_end lin3e775_bill lin3e775_finish.
Local Open Scope Z_scope.
Lemma shift_value q n Y : (2<=q)%nat ->
 evenValue q n false (Y+scale (S q))=evenValue q n true Y.
Proof.
 intro Q.
 assert (D:scale n*scale (S q)=64*scale (q+n-2)).
 { rewrite <-scale_add. replace (n+S q)%nat with (3+(q+n-2))%nat by lia.
   rewrite scale_add. reflexivity. }
 unfold evenValue,afterValue. change (Z.of_nat (hdd false)) with 1.
 change (Z.of_nat (hdd true)) with 0. nia.
Qed.
Theorem finish_switch p h q n T Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat ->
 (6<=G)%N -> aim w G=Y -> through h q n w G ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T true Y i m /\ forall g l rr,(4100<=g)%N ->
 live n true w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap D A (u & W & Nu & Form & Kw & Len & Iw & V & Walk) B.
 subst W. set (W:=(u++repCA (h-1))++[pB;pDp;pB]) in *.
 destruct (Walk 0inf c 0inf) as (b & C & _).
 assert (Cost:Z.of_nat b+Z.of_N (cellsW W)+Z.of_nat (hdd false)=
    Z.of_N (qK (n-1))-T-2*Z.of_nat q-2).
 { rewrite absQ_G in C by lia. change (Z.of_nat (hdd false)) with 1. lia. }
 assert (Enough:(62<=N.of_nat b)%N).
 { pose proof (cellsW_le3 W) as U. rewrite Len in U. rewrite absQ_G in C by lia.
   pose proof (qK_ge (n-1)) as F. pose proof (p4_le h (n-1)%nat ltac:(lia)) as R.
   clear -U F R C Size H Cap. lia. }
 destruct (variable_end p h false u b 4100 0inf 0inf (q+n) (proj1 H) Size Nu Len Cap Enough ltac:(clear;lia))
   as (Nf & Lf & O & _).
 exists (idx (wEof false (u++repCA (h-1)))),(N.of_nat b+9)%N. split.
 - assert (V0:bill q n T false (Y+scale (S q)) (idx (wEof false (u++repCA (h-1)))) (N.of_nat b+9)).
   { refine (bill_exact q n T false _ (u++repCA (h-1)) (N.of_nat b) Nf Lf O _ _).
     - rewrite absT_G in V by lia. unfold aim in A. unfold afterValue.
       replace (Y+scale (S q)) with (Ev w+scale (S q)-Z.of_N (G-2)) by lia.
       exact V.
     - rewrite nat_N_Z. exact Cost. }
   unfold bill in V0. cbv zeta in V0. rewrite shift_value in V0 by lia. exact V0.
 - intros g l rr M.
   destruct (Walk (ls l [2%nat;Z.to_nat v]) c (Dd *> [S0]^^(N.to_nat g) *> rr))
      as (a & Price & Path).
   replace a with b in Path by lia.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (variable_end p h false u b g (ls l [2%nat;Z.to_nat v]) rr (q+n) (proj1 H) Size Nu Len Cap Enough M)))).
Qed.
