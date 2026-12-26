From L3 Require lin3e105_model.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e37_lean lin3e92_inv lin3e108_l1s lin3e134_tok lin3e134_end lin3e134_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma chkS_mono c PKz x n n' ms : (n <= n')%nat -> chkS c PKz x n ms = true -> chkS c PKz x n' ms = true.
Proof.
  intros Hn H. destruct ms as [|[m o] tl]; [reflexivity|]. cbn [chkS] in *. cbv zeta in *.
  apply andb_prop in H as [H H7]. apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite H1, H3, H4, H5, H7. apply Nat.ltb_lt in H2.
  assert (E2 : (m <? n')%nat = true) by (apply Nat.ltb_lt; lia). rewrite E2. cbn [andb].
  apply orb_prop in H6 as [H6|H6].
  - apply Nat.ltb_lt in H6. assert (E6 : (S m <? n')%nat = true) by (apply Nat.ltb_lt; lia). rewrite E6. reflexivity.
  - rewrite H6, orb_true_r. reflexivity.
Qed.
Lemma trl_of_chkW ka : (3 <= ka)%nat -> forall l X i n n' Gx,
  chkW (cqK ka) (2 * pK ka + 2) X n l = true -> X = pK ka + 6 - 4 * Z.of_nat i -> (n <= n')%nat ->
  expOK i (n' + 1) -> (L6K ka <= Gx)%N -> trlOK ka i n' Gx (map fst l).
Proof.
  intros Hk l X i n n' Gx Hc EX Hn He HG. subst X.
  apply (chkS_ok ka Hk); [|exact He|exact HG].
  apply (chkS_mono _ _ _ n n' _ Hn). exact (proj1 (chkW_ok _ _ _ _ _ Hc)).
Qed.
Lemma l5_chkW : chkW (cqK 5) (2 * pK 5 + 2) (2 * Z.of_nat 5 + 23 + 8 * Z.of_nat 108) 433 (endW 5 23 108) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma l5_x : 2 * Z.of_nat 5 + 23 + 8 * Z.of_nat 108 = pK 5 + 6 - 4 * Z.of_nat 1739.
Proof. vm_compute. reflexivity. Qed.
Theorem l5_trl n Gx : (433 <= n)%nat -> expOK 1739 (n + 1) -> (L6K 5 <= Gx)%N -> trlOK 5 1739 n Gx (map fst (endW 5 23 108)).
Proof. intros Hn He HG. exact (trl_of_chkW 5 ltac:(lia) (endW 5 23 108) _ 1739%nat 433%nat n Gx l5_chkW l5_x Hn He HG). Qed.
Theorem gap_m4a ka i j : (2 <= j)%nat -> 0 <= expZ i j -> (tokJ ka i j - 2) mod 4 = 1.
Proof.
  intros Hj He. pose proof (lin3e105_model.tokJ_m12 ka i j Hj ltac:(unfold expZ in He; lia)) as H.
  pose proof (Z.div_mod (tokJ ka i j) 12 ltac:(lia)) as D. rewrite H in D.
  replace (tokJ ka i j - 2) with (1 + (3 * (tokJ ka i j / 12) + 2) * 4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma shift_m4 X d : (X - 4 * d - 12) mod 4 = X mod 4.
Proof. replace (X - 4 * d - 12) with (X + (- d - 3) * 4) by ring. apply Z.mod_add. lia. Qed.
Theorem gap_m4b ka i j : (2 <= j)%nat -> 0 <= expZ i j -> ((14 - tokJ ka i j) / 3) mod 4 = 1.
Proof.
  intros Hj He. pose proof (lin3e105_model.tokJ_m12 ka i j Hj ltac:(unfold expZ in He; lia)) as H.
  pose proof (Z.div_mod (tokJ ka i j) 12 ltac:(lia)) as D. rewrite H in D.
  replace (14 - tokJ ka i j) with ((1 + (- (tokJ ka i j / 12)) * 4) * 3) by lia. rewrite Z.div_mul by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
