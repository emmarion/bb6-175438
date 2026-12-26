From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e92_inv lin3e374_dates lin3e499_align.
Import ListNotations.
From L3 Require Import lin3e504_age lin3e259_trail lin3e257_measured lin3e257_exit lin3h15_base.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Local Notation dated_indices := (@lin3h15_base.dated_indices LINE_).
Definition due ka Q := remB ka irr 2 Q.
Definition old ka Q j := aged ka j (due ka (Q-S j)).
Lemma due_step ka Q : (6<=ka)%nat ->
 due ka (S Q)=lam2*due ka Q+kap2K ka.
Proof.
 pose proof origin_range as OR_.
 intro K. unfold due,remB.
 destruct (dated_indices (S Q)) as (A & B). destruct (dated_indices Q) as (C & D).
 replace (indexB irr 2 (S Q)) with (indexB irr 2 Q+8)%nat by lia.
 replace (waitB irr 2 (S Q)) with (S (S (waitB irr 2 Q))) by lia.
 apply row_value;[exact K|]. rewrite C,D. unfold expOK. lia.
Qed.
Lemma due_mass ka j Q : (6<=ka)%nat ->
 vL lam2 (kap2K ka) (due ka (j+Q))=
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (due ka Q).
Proof.
 intro K. induction j as [|j IH].
 - change (vL lam2 (kap2K ka) (due ka Q)=1*vL lam2 (kap2K ka) (due ka Q)). lia.
 - rewrite Nat.add_succ_l,due_step by exact K.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite <-Z.mul_assoc,<-IH. unfold vL,lam2. lia.
Qed.
Lemma show_mass ka Q j : (6<=ka)%nat -> (j<Q)%nat ->
 muL lam2^Z.of_nat j*vL lam2 (kap2K ka) (due ka (Q-1))=
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intros K J. unfold old. rewrite aged_mass.
 replace (Q-1)%nat with (j+(Q-S j))%nat by lia.
 rewrite due_mass by exact K. rewrite !Z.mul_assoc. f_equal. apply Z.mul_comm.
Qed.
Theorem written_value ka Q j :
 (6<=ka)%nat -> (j<Q)%nat ->
 trailAt (lowD ka 3) (due ka Q) j=old ka Q j.
Proof.
 intros K J.
 change (exitR lam2 (kap2K ka) ((due ka Q-kap2K ka)/lam2) j=old ka Q j).
 replace ((due ka Q-kap2K ka)/lam2) with (due ka (Q-1)).
 2:{ symmetry. apply exact_quotient;[unfold lam2;lia|].
     pose proof (due_step ka (Q-1) K) as T. replace (S (Q-1)) with Q in T by lia. lia. }
 unfold exitR. rewrite (show_mass ka Q j K J).
 rewrite Z.mul_comm,Z.div_mul by (apply Z.pow_nonzero;unfold lam2;lia).
 apply exact_quotient;[unfold lam2;lia|]. unfold vL. lia.
Qed.
End Line.
