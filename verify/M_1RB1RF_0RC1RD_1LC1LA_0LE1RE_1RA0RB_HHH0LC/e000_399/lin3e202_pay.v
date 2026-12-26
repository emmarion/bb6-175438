From L3 Require lin3e0_fastphi lin3e17_law lin3z07_g1r.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import lin3e201_law lin3e126_foldz lin3e60_k5.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma needed_lt t b :
 8*4^(N.of_nat (front t))+4*N.of_nat (front t)+12<=b ->
 (needed t<=N.to_nat b)%nat.
Proof.
 intro H. unfold needed, bneedG. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (lin3e17_law.LpN_Z (front t-1)) as M.
 replace (S (front t-1)) with (front t) in M by (unfold front;lia).
 assert (E: Z.of_N (4^N.of_nat (front t))= (4^Z.of_nat (front t))%Z).
 { rewrite N2Z.inj_pow. f_equal. lia. }
 lia.
Qed.
Lemma actual_room : (needed 3922<=N.to_nat g1r)%nat.
Proof.
 apply needed_lt. eapply N.le_trans;[|exact (proj1 (N.leb_le _ _) lin3z07_g1r.enough)].
 apply N.leb_le. vm_compute. reflexivity.
Qed.
