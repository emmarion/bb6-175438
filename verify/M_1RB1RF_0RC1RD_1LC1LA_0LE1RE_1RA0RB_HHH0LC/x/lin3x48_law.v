From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e51_wakef lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_foldz.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lval mqZ mdZ mrZ mfZ.
From L3 Require Import lin3f79_pot lin3f79_base lin3v07_cell lin3v07_marg.
Local Open Scope Z_scope.
Lemma vfrzE_law s p g2 s1 W G : vfrzE s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (p-1) (N.to_nat (g2-bneedG p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzE in H.
 destruct k;try discriminate H.
 destruct (Nat.even (bres Iv)) eqn:CO;[|discriminate H].
 destruct (bchkG p g2) eqn:CB;[|discriminate H].
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold frz2F in H.
 brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vshort_okL s p g a : vshort s p g=Some a ->
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 unfold vshort. destruct (vfrzE s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN (p-1))) as [v|] eqn:E2;[|discriminate]. intro H.
 pose proof (StepOKL_trans u _ _ v _ _ a (vtrainC_okL (dtsN (p-1)) u v E2) (vendC_okL v false (g-bneedG p) a H)) as B.
 intros W G HR l n r.
 destruct (vfrzE_ok s p g u E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & C1).
 pose proof (vfrzE_law s p g u W G E1 HR) as F1.
 destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & C2 & L2).
 exists W2,G2,n2. split;[exact HR2|]. split.
 - eapply evstep_trans;[exact R1|exact R2].
 - rewrite fbL_len in C1,F1. change (length (endc false)) with 14%nat in *. unfold Law in *. split;lia.
Qed.
