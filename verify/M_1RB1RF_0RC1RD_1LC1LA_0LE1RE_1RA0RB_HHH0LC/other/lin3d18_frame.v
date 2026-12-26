From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma round_c04 H w T : Forall (fun x => x <= 1) H -> T = tE \/ T = t1 ->
  exists Y c, roundT (enc (2 :: H ++ dg w ++ [0])) T = Some (Y, T, c) /\ (c = 0 \/ c = 4).
Proof.
  intros HH HT. rewrite (bridge H w T HH HT). destruct (rnd w) as [[w' c] e].
  eexists _, _. split; [reflexivity|]. destruct e; auto.
Qed.
Lemma phiO_pairform P s : 1 <= s <= 2 * Lp P -> exists h w, h <= 1 /\ phiO P s = 2 :: [h] ++ dg w ++ [0].
Proof.
  intro Hs. unfold phiO. replace (s =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  destruct (s <=? Lp P); eexists _, _; split; [| reflexivity | | reflexivity]; lia.
Qed.
Lemma conjO_c04 P s T : T = tE \/ T = t1 -> 1 <= s <= 2 * Lp P ->
  exists c, roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, c) /\ (c = 0 \/ c = 4).
Proof.
  intros HT Hs. destruct (conjO P s T HT Hs) as [c Hc]. exists c. split; [exact Hc|].
  destruct (phiO_pairform P s Hs) as (h & w & Hh & E). rewrite E in Hc.
  destruct (round_c04 [h] w T (Forall_cons _ Hh (Forall_nil _)) HT) as (Y & c' & HR & Hc'). rewrite Hc in HR.
  inversion HR; subst. exact Hc'.
Qed.
Definition UO (P : nat) (T : tailT) (s : nat) : Z := Ul (FO P T) (enc (phiO P s)) T.
Lemma UO_step P T s : T = tE \/ T = t1 -> 1 <= s <= 2 * Lp P ->
  exists c, (UO P T s = UO P T (s - 1) + Z.of_nat c)%Z /\ (c = 0 \/ c = 4) /\
            roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, c).
Proof.
  intros HT Hs. destruct (conjO_c04 P s T HT Hs) as (c & Hc & Hc4). exists c.
  split; [|split; [exact Hc4 | exact Hc]]. unfold UO. rewrite (Ul_round _ _ _ _ _ _ Hc). lia.
Qed.
Lemma UO_zero P T : UO P T 0 = 0%Z.
Proof. unfold UO. exact (Ul_zero (FO P T)). Qed.
Theorem Ul_phiO_mod4 P T s : T = tE \/ T = t1 -> s <= 2 * Lp P -> exists k, UO P T s = (4 * Z.of_nat k)%Z.
Proof.
  intros HT. induction s as [|s IH]; intro Hs.
  - exists 0. rewrite UO_zero. reflexivity.
  - destruct (UO_step P T (S s) HT ltac:(lia)) as (c & E & Hc & _). replace (S s - 1) with s in E by lia.
    destruct (IH ltac:(lia)) as [k Hk]. destruct Hc as [-> | ->]; [exists k | exists (S k)]; rewrite E, Hk; lia.
Qed.
Lemma UO_nonneg P T s : T = tE \/ T = t1 -> s <= 2 * Lp P -> (0 <= UO P T s)%Z.
Proof. intros HT Hs. destruct (Ul_phiO_mod4 P T s HT Hs) as [k ->]. lia. Qed.
Theorem first_contact P T s0 (e : Z) : T = tE \/ T = t1 -> s0 <= 2 * Lp P -> (e < 0)%Z -> (0 <= UO P T s0 + e)%Z ->
  exists s, 1 <= s <= s0 /\ (0 <= UO P T s + e < 4)%Z /\ UO P T (s - 1) = (UO P T s - 4)%Z /\
            roundT (enc (phiO P s)) T = Some (enc (phiO P (s - 1)), T, 4).
Proof.
  intros HT Hs0 He. induction s0 as [|s IH]; intro H0.
  - rewrite UO_zero in H0. lia.
  - destruct (UO_step P T (S s) HT ltac:(lia)) as (c & E & Hc & HR). replace (S s - 1) with s in E, HR by lia.
    destruct (Z_le_gt_dec 0 (UO P T s + e)) as [Hp|Hn].
    + destruct (IH ltac:(lia) Hp) as (s' & Hs' & Hg & HU & HR'). exists s'. split; [lia|]. auto.
    +
      destruct Hc as [-> | ->]; [lia|]. exists (S s). replace (S s - 1) with s by lia.
      split; [lia|]. split; [lia|]. split; [lia | exact HR].
Qed.
