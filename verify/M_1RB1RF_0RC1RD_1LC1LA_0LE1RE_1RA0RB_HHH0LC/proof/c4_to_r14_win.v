From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3r13_tlaw.
From L3 Require Import c1_to_s8_bor.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3r14_win.
Import lin3s7_blk lin3s7_child.
Lemma cntB_le w : cntB w <= N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. destruct x; cbn [cntB length]; lia. Qed.
Lemma cntC_le w : cntC w <= N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. destruct x; cbn [cntC length]; lia. Qed.
Lemma sD_NF_bnd w : NF w -> 2 * N.of_nat (length w) <= sD w <= 4 * N.of_nat (length w).
Proof. intro H. pose proof (sD_count w H). pose proof (cntB_le w). pose proof (cntC_le w). lia. Qed.
Lemma fits_le j T D E : D <= E -> fits j T E = true -> fits j T D = true.
Proof.
  unfold fits. cbv zeta. intros H F. apply andb_prop in F as [B F].
  apply andb_true_intro. split; [|exact F]. apply N.leb_le in B. apply N.leb_le. lia.
Qed.
Local Open Scope Z_scope.
Definition pw (n : nat) : Z := 4 ^ Z.of_nat n.
Lemma pw_add a b : pw (a + b) = pw a * pw b.
Proof. unfold pw. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Lemma pw_S n : pw (S n) = 4 * pw n.
Proof. unfold pw. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
(* 1 + 16 + ... + 16^(j-1), with the sign reversed. This is also
   an inverse of 15 modulo 4^j. *)
Definition inv15 j := (1 - pw (j+j)) / 15.
Lemma inv15_ok j : 15 * inv15 j + pw j * pw j = 1.
Proof.
  unfold inv15. rewrite pw_add. induction j as [|j IH]; [reflexivity|].
  rewrite pw_S.
  replace (1 - 4 * pw j * (4 * pw j)) with (1 - pw j * pw j + (-pw j * pw j) * 15) by ring.
  rewrite Z.div_add by lia. lia.
Qed.
Local Close Scope Z_scope.
End lin3r14_win.
