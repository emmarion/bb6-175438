From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e508_bound lin3e591_affine lin3e592_bounds lin3e593_short lin3e592_base lin3e592_size lin3e592_limit lin3e592_word lin3e591_price lin3e591_adjust lin3e584_row.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fourth_residue k u j y a d :
 (lock 0 u<=k)%nat -> Z.of_N y=a*corrected k 0 u j+d ->
 residue15 y k (seedValue 2 a d+87*(a*markFactor 0 u j)).
Proof.
 intros H E. pose proof (base_room 0 u).
 exists (a*highTerm 0 (markFactor 0 u j)).
 rewrite E. replace (15*(a*corrected k 0 u j+d)) with (a*(15*corrected k 0 u j)+15*d) by ring.
 rewrite corrected_affine by lia. unfold lowTerm,seedValue. change (rowIndex 0) with 2%nat. ring.
Qed.
Lemma fourth_factor a u j :
 (j<=u/2)%nat -> 1<=a<=16 -> adjusts 0 u (a*markFactor 0 u j).
Proof.
 intros J A. split;[apply Z.divide_mul_r,mark_div;exact J|].
 pose proof (factor_size 0 u j ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)). nia.
Qed.
Lemma fourth_word k u j y a d :
 (lock 0 u<=k)%nat -> (j<=u/2)%nat -> fourthForm a d ->
 Z.of_N y=a*corrected k 0 u j+d ->
 okW (lowW y (testWidth k 0 u)).
Proof.
 intros H J C E. pose proof (base_room 0 u).
 apply (credit_full y 0 u k a d (a*markFactor 0 u j) H).
 - unfold smallShift. destruct C as [[-> ->]|[[-> ->]|[-> ->]]];
   (split;[lia|split;[lia|intros [v V];lia]]).
 - apply fourth_factor;[exact J|unfold fourthForm in C;lia].
 - exact (fourth_residue k u j y a d H E).
 - intros q Q. exact (fourth_seed k a d y q ltac:(lia) C Q).
Qed.
Lemma fourth_last k u j y :
 (lock 0 u<=k)%nat -> (j<=u/2)%nat -> Z.of_N y=corrected k 0 u j+16 ->
 (y mod 256=200)%N.
Proof.
 intros H J E. pose proof (base_room 0 u).
 pose proof (fourth_residue k u j y 1 16 H ltac:(lia)) as R.
 pose proof (low_copy y 0 u k 1 16 _ H (fourth_factor 1 _ _ J ltac:(lia)) R) as A.
 destruct (keep15 y 4 (lock 0 u) _ ltac:(lia) A) as [q Q].
 change (15*Z.of_N y=646840+256*q) in Q.
 apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N y mod 256=200).
 pose proof (Z.mod_pos_bound (Z.of_N y) 256 ltac:(lia)). rewrite Z.mod_eq in * by lia. lia.
Qed.
