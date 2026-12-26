From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3r20_jumpc lin3e9_inv.
Import ListNotations.
From L3 Require Import lin3e508_dist lin3e508_bound lin3e267_law lin3e591_affine lin3e592_bounds lin3e93_sweep.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fourthForm a d :=
 (a=1 /\ d=16) \/ (a=4 /\ d=20) \/ (a=16 /\ d=80).
Lemma fourth_initial a d y : fourthForm a d ->
 residue15 y 21 (seedValue 2 a d) -> okW (lowW y 20).
Proof.
 intros F [q Q]. unfold seedValue in Q. change (constantPart 2) with 646600 in Q.
 change (p4 21) with 4398046511104 in Q.
 assert (R:(y mod 4398046511104=1466015546824 \/ y mod 4398046511104=1466015676148 \/
   y mod 4398046511104=1466016193488)%N).
 { pose proof (Z.mod_pos_bound (Z.of_N y) 4398046511104 ltac:(lia)).
   destruct F as [[-> ->]|[[-> ->]|[-> ->]]];[left|right;left|right;right];
   apply N2Z.inj;rewrite N2Z.inj_mod;
   change (Z.of_N 4398046511104) with 4398046511104;
   rewrite Z.mod_eq in * by lia;
   first [change (Z.of_N 1466015546824) with 1466015546824;lia|
          change (Z.of_N 1466015676148) with 1466015676148;lia|
          change (Z.of_N 1466016193488) with 1466016193488;lia]. }
 rewrite lowW_mod. change (4^N.of_nat 21)%N with 4398046511104%N.
 destruct R as [->|[->| ->]];apply okb_ok;vm_compute;reflexivity.
Qed.
Lemma fourth_seed k a d y q : (21<=k)%nat -> fourthForm a d ->
 Z.of_N y=a*target k 2+d+q*mZ 20 -> okW (lowW y 20).
Proof.
 intros K C E. apply (fourth_initial a d y C).
 pose proof (target_affine k 2 ltac:(lia)) as R.
 exists (a*p4 (k-21)*basePart 2+15*q).
 replace (p4 k) with (p4 21*p4 (k-21)) in R by (rewrite <-quad_plus;f_equal;lia).
 change (mZ 20) with (p4 21) in E.
 unfold seedValue. rewrite E.
 replace (15*(a*target k 2+d+q*p4 21)) with (a*(15*target k 2)+15*d+15*q*p4 21) by ring.
 rewrite R. ring.
Qed.
