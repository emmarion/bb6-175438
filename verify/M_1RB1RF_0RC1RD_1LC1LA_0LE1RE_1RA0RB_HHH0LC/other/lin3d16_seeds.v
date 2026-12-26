From L3 Require Import lin3k_phi lin3d14_kappa lin3d16_epk lin3d16_comp.
From Coq Require Import List Arith Lia ZArith.
Local Open Scope Z_scope.
Definition pk (n : nat) : nat := match n with O => 13 | S n' => 46 * Lp n' + 13 end.
Definition muk (n : nat) : Z := 2 * Z.of_nat (pk n) + 3.
Definition dk (n : nat) : Z := 12 * 4 ^ Z.of_nat (S n).
Definition eAk (n : nat) : Z := Sc (pk n) + dk n.
Definition eBk (n : nat) : Z := - 3 * eAk n + Fc (pk n) + 24 + dk n.
Definition zm2 (n : nat) : Z := eAk n - 6.
Definition z0k (n : nat) : Z := 4 * zm2 n - 3 * eBk n.
Definition z1k (n : nat) : Z := 4 * eBk n - 3 * z0k n.
Definition ok_ (n : nat) : Z := eBk n - zm2 n.
Definition ck (n : nat) : Z := z1k n - eBk n.
Lemma e_pkn n : e (pk n) = if Nat.eqb n 0 then 1 else -1.
Proof. destruct n as [|n]; [exact e_p1 | apply e_pk_all]. Qed.
Lemma q_Lp n : 4 ^ Z.of_nat (S (S n)) = 12 * Z.of_nat (Lp n) + 4.
Proof. pose proof (Lp_Z n) as H. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. Qed.
Theorem eA_form n : 2 * eAk n = - (7 * muk n + 1) - 2 * e (pk n) + 2 * dk n.
Proof. unfold eAk, muk. pose proof (S_closed (pk n)). replace (Z.of_nat (2 * pk n + 3)) with (2 * Z.of_nat (pk n) + 3) in * by lia. lia. Qed.
Theorem eB_form n : 2 * eBk n = 5 * muk n + 65 - 2 * e (pk n) - 4 * dk n.
Proof.
  unfold eBk. pose proof (eA_form n) as H. pose proof (F_closed (pk n)) as HF. unfold muk in *.
  replace (Z.of_nat (2 * pk n + 3)) with (2 * Z.of_nat (pk n) + 3) in * by lia. lia.
Qed.
Theorem level1 : muk O = 29 /\ dk O = 48 /\ eAk O = -55 /\ eBk O = 8 /\ z0k O = -268 /\ z1k O = 836 /\
                 ok_ O = 69 /\ ck O = 828 /\ Tthr (pk O) = 42.
Proof.
  assert (E : e 13 = 1) by exact e_p1.
  pose proof (S_closed 13) as HS. pose proof (F_closed 13) as HF.
  change (Z.of_nat (2 * 13 + 3)) with 29 in HS, HF. rewrite E in HS, HF.
  assert (Hd : dk O = 48) by reflexivity.
  assert (HA : eAk O = -55) by (unfold eAk; change (pk O) with 13%nat; rewrite Hd; lia).
  assert (HB : eBk O = 8) by (unfold eBk; rewrite HA; change (pk O) with 13%nat; rewrite Hd; lia).
  assert (HT : Tthr (pk O) = 42) by (unfold Tthr; change (pk O) with 13%nat; rewrite E; reflexivity).
  unfold ck, ok_, z1k, z0k, zm2. rewrite HA, HB, Hd, HT. repeat split; reflexivity.
Qed.
Theorem level_closed n : let a := Z.of_nat (Lp n) in
  muk (S n) = 92 * a + 29 /\ dk (S n) = 144 * a + 48 /\ Tthr (pk (S n)) = 138 * a + 40 /\
  eAk (S n) = - 53 - 178 * a /\ eBk (S n) = 10 - 58 * a /\
  z0k (S n) = - 266 - 538 * a /\ z1k (S n) = 838 + 1382 * a /\
  ok_ (S n) = 69 + 120 * a /\ ck (S n) = 828 + 1440 * a.
Proof.
  intro a. pose proof (e_pk_all n) as E. pose proof (q_Lp n) as Q.
  pose proof (eA_form (S n)) as HA. pose proof (eB_form (S n)) as HB.
  assert (Hmu : muk (S n) = 92 * a + 29) by (unfold muk, pk, a; rewrite Nat2Z.inj_add, Nat2Z.inj_mul; lia).
  assert (Hd : dk (S n) = 144 * a + 48) by (unfold dk; rewrite Q; unfold a; lia).
  unfold pk in *. rewrite E in *. rewrite Hmu, Hd in *.
  assert (HT : Tthr (46 * Lp n + 13) = 138 * a + 40)
    by (unfold Tthr; rewrite E, Nat2Z.inj_add, Nat2Z.inj_mul; unfold a; lia).
  unfold ck, ok_, z1k, z0k, zm2. cbn [pk]. rewrite HT. repeat split; lia.
Qed.
Theorem regimes n :
  eAk n <= - Tthr (pk n) /\ Z.odd (eAk n) = true /\ - Tthr (pk n) < eBk n /\ Z.even (eBk n) = true.
Proof.
  destruct n as [|n].
  - destruct level1 as (_ & _ & HA & HB & _ & _ & _ & _ & HT). rewrite HA, HB, HT. repeat split; reflexivity || lia.
  - pose proof (level_closed n) as H. cbn zeta in H. destruct H as (_ & _ & HT & HA & HB & _).
    rewrite HT, HA, HB. pose proof (Lp_pos n). set (a := Z.of_nat (Lp n)).
    repeat split; try lia.
    + replace (-53 - 178 * a) with (1 + 2 * (- 27 - 89 * a)) by lia. rewrite Z.odd_add_mul_2. reflexivity.
    + replace (10 - 58 * a) with (2 * (5 - 29 * a)) by lia. apply Z.even_mul.
Qed.
