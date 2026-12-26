From BusyCoq Require Import Individual62.
From L3 Require Import lin3e19_can lin3e21_reg.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma exc_shift A t : exc (A * p4 t) = exc A.
Proof.
  pose proof (exc_add A 0 t ltac:(pose proof (p4_pos t); lia)) as H. rewrite N.add_0_r in H. rewrite H.
  change (exc 0) with 0%Z. lia.
Qed.
Lemma exc_c1 ka : (3 <= ka)%nat -> exc (120 * p4 ka + 347) = (-2)%Z.
Proof.
  intro H. destruct (Nat.eq_dec ka 3) as [->|H3]; [vm_compute; reflexivity|].
  destruct (Nat.eq_dec ka 4) as [->|H4]; [vm_compute; reflexivity|].
  replace ka with ((ka - 5) + 5)%nat by lia. rewrite p4_add.
  replace (120 * (p4 (ka - 5) * p4 5) + 347) with ((120 * p4 (ka - 5)) * p4 5 + 347) by lia.
  rewrite exc_add by (vm_compute; reflexivity). rewrite exc_shift. vm_compute. reflexivity.
Qed.
Lemma exc_m1 ka b : (3 <= ka)%nat -> b < 256 -> exc (48 * p4 ka + b) = exc b.
Proof.
  intros H Hb. replace ka with ((ka - 2) + 2)%nat by lia. rewrite p4_add.
  replace (48 * (p4 (ka - 2) * p4 2) + b) with ((3 * p4 (ka - 2)) * p4 4 + b) by (change (p4 4) with 256; change (p4 2) with 16; lia).
  rewrite exc_add by exact Hb.
  replace (3 * p4 (ka - 2)) with (3 * p4 (ka - 2)) by reflexivity. rewrite exc_shift. change (exc 3) with 0%Z. lia.
Qed.
Fixpoint Xr (b : N) (n : nat) : N := match n with O => b | S n' => 16 * Xr b n' + 88 end.
Lemma exc_Xr5 b : forall n, exc (Xr b n + 5) = (exc (b + 5) - Z.of_nat n)%Z.
Proof.
  induction n as [|n IH]; [cbn [Xr]; lia|]. cbn [Xr].
  replace (16 * Xr b n + 88 + 5) with ((Xr b n + 5) * p4 2 + 13) by (change (p4 2) with 16; lia).
  rewrite exc_add by (vm_compute; reflexivity). rewrite IH. change (exc 13) with (-1)%Z. lia.
Qed.
Lemma exc_XrS b n : exc (Xr b (S n)) = (exc (b + 5) - Z.of_nat n + 1)%Z.
Proof.
  cbn [Xr]. replace (16 * Xr b n + 88) with ((Xr b n + 5) * p4 2 + 8) by (change (p4 2) with 16; lia).
  rewrite exc_add by (vm_compute; reflexivity). rewrite exc_Xr5. change (exc 8) with 1%Z. lia.
Qed.
Definition Xo := Xr 11736.
Definition Xe := Xr 7640.
Definition To := Xr 3544.
Lemma exc_Xo n : exc (Xo n) = (- Z.of_nat n)%Z.
Proof. destruct n as [|n]; [vm_compute; reflexivity|]. unfold Xo. rewrite exc_XrS. change (exc (11736 + 5)) with (-2)%Z. lia. Qed.
Lemma exc_Xe n : exc (Xe n) = (- 2 - Z.of_nat n)%Z.
Proof. destruct n as [|n]; [vm_compute; reflexivity|]. unfold Xe. rewrite exc_XrS. change (exc (7640 + 5)) with (-4)%Z. lia. Qed.
Lemma exc_To n : exc (To n) = (- 1 - Z.of_nat n)%Z.
Proof. destruct n as [|n]; [vm_compute; reflexivity|]. unfold To. rewrite exc_XrS. change (exc (3544 + 5)) with (-3)%Z. lia. Qed.
Fixpoint lr (b : N) (n : nat) : N := match n with O => b | S n' => 16 * lr b n' + 5 end.
Lemma Xr_eq b l0 e0 q : 5 * b + 5 * (64 * l0 + 27) + 1 = q * e0 ->
  forall n, 5 * Xr b n + 5 * (64 * lr l0 n + 27) + 1 = q * (e0 * 16 ^ N.of_nat n).
Proof.
  intros H0. induction n as [|n IH]; [cbn [Xr lr]; rewrite N.mul_1_r; exact H0|].
  cbn [Xr lr]. replace (N.of_nat (S n)) with (N.succ (N.of_nat n)) by lia. rewrite N.pow_succ_r'.
  revert IH. generalize (16 ^ N.of_nat n), (Xr b n), (lr l0 n). intros E x l IH.
  replace (q * (e0 * (16 * E))) with (16 * (q * (e0 * E))) by lia. rewrite <- IH. lia.
Qed.
