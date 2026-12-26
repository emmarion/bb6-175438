From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e92_crossz lin3e134_tok.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma no_first ka i :
 (3<=ka)%nat -> 0<=expZ i 2 ->
 4*2^pK ka<=15*Yq ka i 2 ->
 forall j, (2<=j)%nat -> 0<=expZ i j ->
 tokJ ka i j<=14 /\ ~capK ka<=tokJ ka i j.
Proof.
 intros K E H j J. assert (P:0<2^pK ka) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 induction J as [|j J IH];intro X.
 - rewrite (full_Y ka K i 2 (le_n _) E),(cross_Y ka K i 2 (le_n _) E). lia.
 - pose proof (Yq_j1 ka K i j J X) as D.
   pose proof (IH ltac:(unfold expZ in *;lia)) as [B _].
   rewrite (full_Y ka K i j J ltac:(unfold expZ in *;lia)) in B.
   rewrite (full_Y ka K i (S j) ltac:(lia) X),(cross_Y ka K i (S j) ltac:(lia) X). lia.
Qed.
Lemma terminal_factor ka i :
 0<=expZ i 2 -> pK ka=expZ i 2+29 ->
 4*2^29<=15*(1479*cqK ka) ->
 4*2^pK ka<=15*Yq ka i 2.
Proof.
 intros E D H. unfold Yq. rewrite p2_pow.
 change (4*2^pK ka<=15*(1479*cqK ka*1*2^expZ i 2)).
 rewrite D,Z.pow_add_r by lia.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (2^expZ i 2) ltac:(apply Z.pow_nonneg;lia) H) as B.
 replace (4*2^29*2^expZ i 2) with (4*(2^expZ i 2*2^29)) in B by ring.
 rewrite Z.mul_1_r,(Z.mul_assoc 15). exact B.
Qed.
Theorem no_cross7844 j : (2<=j)%nat -> 0<=expZ 7844 j ->
 tokJ 6 7844 j<=14 /\ ~capK 6<=tokJ 6 7844 j.
Proof.
 assert (E:0<=expZ 7844 2) by (vm_compute;discriminate).
 exact (no_first 6 7844 ltac:(lia) E (terminal_factor 6 7844 E
  ltac:(vm_compute;reflexivity) ltac:(vm_compute;discriminate)) j).
Qed.
