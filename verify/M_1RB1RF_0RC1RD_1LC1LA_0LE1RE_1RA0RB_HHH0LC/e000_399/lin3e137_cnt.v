From BusyCoq Require BB62 Helper.
From L3 Require lin3d31_death lin3w_wipe.
From L3 Require Import lin3e78_old.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3d26_debris lin3d27_death lin3e69_seq lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e63_step lin3e72_ind lin3e69_stop lin3e16_res lin3e72_join lin3e96_ind lin3e91_chain.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition kL (m : nat) : nat := lin3e63_step.kOf (seqL m).
Lemma pow4_lin (n : nat) : 3 * Z.of_nat n + 1 <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma kL_closed m :
  3 * (2 * Z.of_nat (kL m) + Z.of_nat m + (if Nat.even m then 4 else 5) - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof.
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _). assert (Hm : (1 <= S m)%nat) by lia.
  destruct (kOf_par (S m) (seqL m) Hm HN HL) as [Ko Ke].
  pose proof (lev_pa (S m) (seqL m) Hm HN HL) as Pa. pose proof (lev_a4 (S m) (seqL m) Hm HN HL) as A4.
  replace (m + 2)%nat with (S (S m)) by lia. unfold kL.
  destruct (Nat.even m) eqn:E.
  - assert (Ho : Nat.odd (S m) = true) by (rewrite Nat.odd_succ; exact E). specialize (Ko Ho). lia.
  - assert (He : Nat.even (S m) = true).
    { rewrite Nat.even_succ. unfold Nat.odd. rewrite E. reflexivity. }
    specialize (Ke He). lia.
Qed.
Lemma atom4 m : exists q, 4 ^ Z.of_nat (m + 2) - 1 = 3 * (4 * q + 1) /\ Z.of_nat m + 1 <= q.
Proof.
  assert (D : exists t, 4 ^ Z.of_nat (m + 1) - 1 = 3 * t).
  { induction m as [|m IH]; [exists 1; reflexivity|]. destruct IH as [t Et].
    exists (4 * t + 1). replace (S m + 1)%nat with (S (m + 1)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  destruct D as [t Et]. exists t.
  pose proof (pow4_lin (m + 1)) as B.
  replace (m + 2)%nat with (S (m + 1)) by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma kL_form m : exists q r : Z, Z.of_nat m + 1 <= q /\ Z.of_nat m = 2 * r + (if Nat.even m then 0 else 1) /\ 0 <= r /\
  Z.of_nat (kL m) = 23 * (4 * q + 1) - r + (if Nat.even m then 4 else 3).
Proof.
  destruct (atom4 m) as (q & Eq & Hq). pose proof (kL_closed m) as K. rewrite Eq in K.
  exists q, (Z.of_nat (m / 2)).
  pose proof (Nat.div_mod_eq m 2) as DM.
  destruct (Nat.even m) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h Eh]. assert (m mod 2 = 0)%nat by (rewrite Eh, Nat.mul_comm; apply Nat.Div0.mod_mul). lia.
  - assert (O : Nat.odd m = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh].
    assert (m mod 2 = 1)%nat by (rewrite Eh, Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add; reflexivity). lia.
Qed.
Lemma kL_ge m : (23 * m + 100 <= kL m)%nat.
Proof. destruct (kL_form m) as (q & r & Hq & Em & Hr & Ek). destruct (Nat.even m); lia. Qed.
Lemma Zeven_nat (n : nat) : Nat.even n = Z.even (Z.of_nat n).
Proof.
  destruct (Nat.even n) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h ->]. rewrite Nat2Z.inj_mul. symmetry. apply Z.even_spec. exists (Z.of_nat h). lia.
  - assert (O : Nat.odd n = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h ->]. symmetry.
    replace (Z.of_nat (2 * h + 1)) with (1 + 2 * Z.of_nat h) by lia.
    rewrite Z.even_add_mul_2. reflexivity.
Qed.
Definition hf (m : nat) : nat := ((m + 1) / 2)%nat.
Lemma hf_form m r : Z.of_nat m = 2 * r + (if Nat.even m then 0 else 1) -> Z.of_nat (hf m) = r + (if Nat.even m then 0 else 1).
Proof.
  intro E. unfold hf. pose proof (Nat.div_mod_eq (m + 1) 2) as DM. pose proof (Nat.mod_upper_bound (m + 1) 2 ltac:(lia)) as MB.
  destruct (Nat.even m); lia.
Qed.
Theorem kL_par m : Nat.even (kL m) = Nat.odd (hf m).
Proof.
  destruct (kL_form m) as (q & r & Hq & Em & Hr & Ek). pose proof (hf_form m r Em) as Eh.
  unfold Nat.odd. rewrite !Zeven_nat, Ek, Eh.
  destruct (Nat.even m).
  - replace (23 * (4 * q + 1) - r + 4) with ((27 - r) + 2 * (46 * q)) by lia. rewrite Z.even_add_mul_2.
    replace (27 - r) with ((r + 0) + 1 + 2 * (13 - r)) by lia. rewrite Z.even_add_mul_2.
    rewrite Z.even_add. cbn [Z.even]. destruct (Z.even (r + 0)); reflexivity.
  - replace (23 * (4 * q + 1) - r + 3) with ((26 - r) + 2 * (46 * q)) by lia. rewrite Z.even_add_mul_2.
    replace (26 - r) with ((r + 1) + 1 + 2 * (12 - r)) by lia. rewrite Z.even_add_mul_2.
    rewrite Z.even_add. cbn [Z.even]. destruct (Z.even (r + 1)); reflexivity.
Qed.
Definition cntA (m : nat) (irr : bool) : nat :=
  if Nat.even m then (if irr then kL m - 1 else kL m)%nat else (if irr then kL m else S (kL m)).
Lemma DthAt_cnt m Fb1 irr gd R : exists L,
  DthAt m Fb1 irr gd R =
  lin3w_wipe.CHr (resN L (map (lin3e78_old.chk (S m + 2)%nat) (seq (if irr then 1 else 0)%nat (cntA m irr))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S m + 2)%nat) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Proof.
  unfold DthAt, cntA, kL. destruct (Nat.even m); [unfold DthO|unfold DthE]; eexists; reflexivity.
Qed.
Definition cntF (m : nat) : nat := if Nat.even m then (kL m - 1)%nat else S (kL m).
Lemma kL_ev m : Nat.even m = true -> 3 * (2 * Z.of_nat (kL m) + Z.of_nat m + 4 - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof. intro E. pose proof (kL_closed m) as K. rewrite E in K. exact K. Qed.
Lemma kL_od m : Nat.even m = false -> 3 * (2 * Z.of_nat (kL m) + Z.of_nat m + 5 - 12) = 46 * (4 ^ Z.of_nat (m + 2) - 1).
Proof. intro E. pose proof (kL_closed m) as K. rewrite E in K. exact K. Qed.
Lemma kL_num m (P c v : Z) : 4 ^ Z.of_nat (m + 2) = P -> (if Nat.even m then 4 else 5) = c ->
  3 * (2 * v + Z.of_nat m + c - 12) = 46 * (P - 1) -> Z.of_nat (kL m) = v.
Proof.
  intros EP Ec Ev. pose proof (kL_closed m) as K. rewrite EP, Ec in K. revert K. generalize (Z.of_nat (kL m)). intros x K. lia.
Qed.
Lemma kL_vals : Z.of_nat (kL 0) = 119 /\ Z.of_nat (kL 1) = 486 /\ Z.of_nat (kL 2) = 1958 /\ Z.of_nat (kL 3) = 7845 /\
  Z.of_nat (kL 4) = 31397 /\ Z.of_nat (kL 5) = 125604 /\ Z.of_nat (kL 6) = 502436 /\ Z.of_nat (kL 7) = 2009763.
Proof.
  split; [exact (kL_num 0 16 4 119 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 1 64 5 486 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 2 256 4 1958 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 3 1024 5 7845 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 4 4096 4 31397 eq_refl eq_refl eq_refl)|]. split; [exact (kL_num 5 16384 5 125604 eq_refl eq_refl eq_refl)|].
  split; [exact (kL_num 6 65536 4 502436 eq_refl eq_refl eq_refl)|exact (kL_num 7 262144 5 2009763 eq_refl eq_refl eq_refl)].
Qed.
Lemma cntF_Z m : Z.of_nat (cntF m) = Z.of_nat (kL m) + (if Nat.even m then -1 else 1).
Proof. pose proof (kL_ge m) as G. unfold cntF. destruct (Nat.even m); lia. Qed.
Lemma cntF_vals : Z.of_nat (cntF 1) = 487 /\ Z.of_nat (cntF 2) = 1957 /\ Z.of_nat (cntF 3) = 7846 /\ Z.of_nat (cntF 4) = 31396 /\
  Z.of_nat (cntF 5) = 125605 /\ Z.of_nat (cntF 6) = 502435 /\ Z.of_nat (cntF 7) = 2009764.
Proof.
  destruct kL_vals as (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  rewrite !cntF_Z, H1, H2, H3, H4, H5, H6, H7. repeat split; reflexivity.
Qed.
