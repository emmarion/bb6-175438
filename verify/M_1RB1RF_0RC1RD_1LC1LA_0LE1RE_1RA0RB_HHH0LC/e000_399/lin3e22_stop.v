From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e15_psi lin3e19_can lin3e22_climb lin3e22_aend lin3e22_fam.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition cKap (k : nat) : N := 348 + 120 * p4 k.
Definition DKap (k : nat) : N := 80 * p4 k - 8.
Definition x0Kap (k : nat) : N := (68 + 40 * p4 k) / 3.
Lemma p4_mod3 k : exists m, p4 k = 3 * m + 1.
Proof.
  induction k as [|k [m IH]]; [exists 0; reflexivity|]. exists (4 * m + 1). rewrite pow4_S, IH. lia.
Qed.
Lemma x0Kap_15 k : 15 * x0Kap k = cKap k + DKap k.
Proof.
  unfold x0Kap, cKap, DKap. destruct (p4_mod3 k) as [m ->].
  replace (68 + 40 * (3 * m + 1)) with ((36 + 40 * m) * 3) by lia. rewrite N.div_mul by lia. lia.
Qed.
Lemma DKap_le k : DKap k <= 15 * x0Kap k.
Proof. rewrite x0Kap_15. lia. Qed.
Theorem xs_closed k j : 15 * xs (x0Kap k) (DKap k) j = cKap k * 16 ^ N.of_nat j + DKap k.
Proof.
  rewrite (xs_inv _ _ (DKap_le k) j), x0Kap_15. replace (cKap k + DKap k - DKap k) with (cKap k) by lia. lia.
Qed.
Lemma p16_p4 j : 16 ^ N.of_nat j = p4 (2 * j).
Proof. rewrite Nat2N.inj_mul, N.pow_mul_r. reflexivity. Qed.
Theorem stop_iff k P j : (1 <= k)%nat -> (k + 2 <= P)%nat ->
  (xs (x0Kap k) (DKap k) j < 2 * p4 P <-> (2 * j + k + 2 <= P)%nat).
Proof.
  intros Hk HP. pose proof (xs_closed k j) as E. rewrite p16_p4 in E.
  set (X := xs (x0Kap k) (DKap k) j) in *. clearbody X. unfold cKap, DKap in E.
  pose proof (p4_pos k) as Pk. pose proof (p4_pos (2 * j)) as Pj.
  assert (EKJ : p4 k * p4 (2 * j) = p4 (k + 2 * j)) by (rewrite p4_add; reflexivity).
  split.
  - intro Hlt. destruct (Nat.le_gt_cases (2 * j + k + 2) P) as [|Hgt]; [assumption|exfalso].
    pose proof (p4_le P (S (k + 2 * j)) ltac:(lia)) as B. rewrite pow4_S in B.
    set (a := p4 k) in *. set (b := p4 (2 * j)) in *. set (ab := p4 (k + 2 * j)) in *.
    assert (E2 : (348 + 120 * a) * b = 348 * b + 120 * ab) by (rewrite <- EKJ; ring). lia.
  - intro Hle.
    assert (EP : p4 P = 16 * p4 (P - 2)).
    { replace P with (S (S (P - 2))) at 1 by lia. rewrite !pow4_S. lia. }
    pose proof (p4_le (k + 2 * j) (P - 2) ltac:(lia)) as B1.
    pose proof (p4_le (S (2 * j)) (P - 2) ltac:(lia)) as B2. rewrite pow4_S in B2.
    pose proof (p4_le k (P - 2) ltac:(lia)) as B3.
    set (a := p4 k) in *. set (b := p4 (2 * j)) in *. set (ab := p4 (k + 2 * j)) in *. set (c := p4 (P - 2)) in *.
    assert (E2 : (348 + 120 * a) * b = 348 * b + 120 * ab) by (rewrite <- EKJ; ring). lia.
Qed.
Definition winsB (p k0 jw kap j0 : nat) : bool :=
  win0 p k0 jw (x0Kap kap) &&
  forallb (fun i => winA p k0 jw (xs (x0Kap kap) (DKap kap) i)) (seq 1 j0) && Nat.leb (S jw) (2 * j0).
Theorem counter_all p k0 jw kap j0 : winsB p k0 jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  forall j, (2 * j + kap + 2 <= S p)%nat -> forall G g, 6 <= G -> 4100 <= g ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (xs (x0Kap kap) (DKap kap) j + 2 * p4 (S p)))%Z ->
  (0 <= gOf p (xs (x0Kap kap) (DKap kap) j) g)%Z -> FreshRun p (xs (x0Kap kap) (DKap kap) j) G g.
Proof.
  unfold winsB. intros HB Hk HP j Hj G g HG Hg ET Hroom.
  apply andb_prop in HB as [HB H3]. apply andb_prop in HB as [H1 H2]. apply Nat.leb_le in H3.
  rewrite forallb_forall in H2.
  pose proof (proj2 (stop_iff kap (S p) j Hk HP) Hj) as Hxlt.
  destruct j as [|j].
  - exact (e22_fresh0 p k0 jw _ G g H1 Hxlt HG Hg ET Hroom).
  - destruct (Nat.le_gt_cases (S j) j0) as [Hle|Hgt].
    + apply (e22_fresh p k0 jw _ G g); try assumption. apply H2. apply in_seq. lia.
    + replace (S j) with (j0 + (S j - j0))%nat in * by lia.
      apply (e22_cycle (x0Kap kap) (DKap kap) (DKap_le kap) p k0 jw j0 (S j - j0) G g H3); try assumption.
      apply H2. apply in_seq. destruct j0; [lia|]. lia.
Qed.
