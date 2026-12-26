From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_ddj lin3e17_law lin3e17_bval lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
Local Open Scope Z_scope.
Definition afterValue n Y := scale n*(Y+6*Z.of_N (LpN n)-6)-cK n.
Definition evenValue q n hb Y :=
 2048*scale (q+n-2)*(Z.of_nat (hdd hb)+1)+12-32*afterValue n Y.
Definition bill q n T hb Y i m :=
 let L:=(q+n+3)%nat in let E:=evenValue q n hb Y in
 (i<LpN L)%N /\
 3*Z.of_N i+Z.of_N m+3=E+Z.of_N (qK (n-1))-T-2*Z.of_nat q+8+2*Z.of_nat L /\
 psi (FE L tE) i=E-4*Z.of_nat L-8.
Lemma bill_exact q n T hb Y u b :
 NF u -> (length u+3=q+n)%nat -> okG (wEof hb u) ->
 Ev (u++[pB;pDp;pB])=afterValue n Y ->
 Z.of_N b+Z.of_N (cellsW (u++[pB;pDp;pB]))+Z.of_nat (hdd hb)=
 Z.of_N (qK (n-1))-T-2*Z.of_nat q-2 ->
 bill q n T hb Y (idx (wEof hb u)) (b+9).
Proof.
 intros N0 L K V C.
 pose proof (Ev_wE hb u N0) as A. rewrite V in A.
 replace (S (length u)) with (q+n-2)%nat in A by lia.
 assert (J:length (wEof hb u)=(q+n+3)%nat) by (rewrite wE_length;lia).
 pose proof (cells_wE hb u N0) as D.
 pose proof (idx3 _ (okG_fex _ K)) as B. rewrite J in B.
 pose proof (psiE_Ev _ _ K J) as F.
 pose proof (proj1 (proj2 (okG_blk _ K))) as I. rewrite J in I.
 unfold bill,evenValue,scale. split;[exact I|]. split;lia.
Qed.
