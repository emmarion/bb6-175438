From L3 Require lin3c1_entry.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e107_cons lin3e201_law lin3e201_apply lin3e202_five lin3e98_real lin3e35_kap.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bottom_length p : 1<=p ->
 Z.of_nat (length (fzBL p 0))=(17+6*Z.of_nat p+Z.of_N (kapG 2 p))%Z.
Proof.
 intro P. pose proof (lin3c1_entry.Lp_ge5 _ P).
 pose proof (fz_cells p ltac:(lia)) as F.
 unfold fzBL. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl length] in F |- *. lia.
Qed.
Lemma frozen_low :
 (Z.of_nat (length (fzBL (front (t0 1)) 0)) mod 4=2)%Z.
Proof.
 rewrite five_t. change (front 3922) with (11765+8).
 rewrite bottom_length by (apply Nat.leb_le;vm_compute;reflexivity).
 rewrite (kapG_split 8 11765 2 ltac:(apply N.leb_le;reflexivity) ltac:(vm_compute;discriminate)).
 vm_compute. reflexivity.
Qed.
