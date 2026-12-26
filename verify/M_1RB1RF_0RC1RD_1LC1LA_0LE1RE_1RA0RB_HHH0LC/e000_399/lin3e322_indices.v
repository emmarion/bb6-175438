From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e257_gate lin3e41_tow lin3e313_index lin3e34_tr.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma threshold_cut d r n i :
 (2<=dlam d)%Z -> (0<=vL (dlam d) (dkap d) r)%Z ->
 S i<=n -> roomR d r i -> ~roomR d r (S i) ->
 first_bad d r n=S i.
Proof.
 intros L V B A C.
 assert (N:~roomR d r n).
 { intro H. exact (C (capS_anti _ _ _ _ n (S i) L (conj V (Z.le_refl _)) B H)). }
 destruct (cut_at d r n L V N) as [J E].
 pose proof (proj2 (E i) A).
 assert (U:~S i<first_bad d r n) by exact (fun X=>C (proj1 (E (S i)) X)).
 lia.
Qed.
Local Open Scope Z_scope.
Lemma positive_for_cut l k M r i :
 2<=l -> 0<=k -> 0<=M -> 0<=i ->
 ~muL l^i*vL l k r<=l^i*vL l k M ->
 0<=vL l k r.
Proof.
 intros L K A I0 N. apply Z.nlt_ge. intro H. apply N.
 eapply Z.le_trans with 0.
 - apply Z.mul_nonneg_nonpos;[apply Z.pow_nonneg;unfold muL;lia|lia].
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|unfold vL;nia].
Qed.
Local Open Scope nat_scope.
Local Opaque first_bad vL outR.
