From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3e17_word.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3d18_frame lin3d18_late lin3e9_unit lin3e15_psi lin3s7_blk lin3r20_round lin3r20_jumpc lin3e101_hand lin3e16_child lin3e16_turn lin3e65_child.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma land_unique P Lam s1 s2 : s1 <= 2 * Lp P -> s2 <= 2 * Lp P -> 1 <= s1 -> 1 <= s2 ->
  UO P t1 s1 = Lam -> UO P t1 (s1 - 1) = (Lam - 4)%Z -> UO P t1 s2 = Lam -> UO P t1 (s2 - 1) = (Lam - 4)%Z -> s1 = s2.
Proof.
  intros H1 H2 P1 P2 A1 B1 A2 B2.
  destruct (Nat.lt_trichotomy s1 s2) as [H|[H|H]]; [|exact H|].
  - pose proof (lin3d18_late.UO_mono P s1 (s2 - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (lin3d18_late.UO_mono P s2 (s1 - 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma LandOK_of P Lam s0 : 1 <= s0 <= 2 * Lp P -> UO P t1 s0 = Lam -> UO P t1 (s0 - 1) = (Lam - 4)%Z -> NF (blkS P s0) -> LandOK P Lam.
Proof.
  intros H0 A B HN s' Hs' A' B'. rewrite (land_unique P Lam s' s0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A' B' A B). exact HN.
Qed.
Lemma UO_word P hb w : okG w -> length w = P -> (1 <= idx w)%N ->
  N.to_nat (stOf P hb (idx w)) <= 2 * Lp P /\ 1 <= N.to_nat (stOf P hb (idx w)) /\
  UO P t1 (N.to_nat (stOf P hb (idx w))) = (Ev w + Kc (FO P t1) (regN hb) + 1 + cO P 0)%Z /\
  blkS P (N.to_nat (stOf P hb (idx w))) = w /\ hbS P (N.to_nat (stOf P hb (idx w))) = hb.
Proof.
  intros HG HL H1. destruct (okG_blk w HG) as (_ & Hlt & Hb). rewrite HL in Hlt, Hb.
  destruct (stOf_spec P hb (idx w) Hlt H1) as (_ & _ & _ & Hm). pose proof (LpN_eq P) as EL.
  assert (Hle : N.to_nat (stOf P hb (idx w)) <= 2 * Lp P) by lia.
  assert (Hrh : hbS P (N.to_nat (stOf P hb (idx w))) = hb /\ rhoS P (N.to_nat (stOf P hb (idx w))) = idx w).
  { unfold rhoS, hbS. rewrite N2Nat.id. unfold stOf, offR. cbn [isOdd levF]. destruct hb; cbn [regN N.eqb Pos.eqb].
    - destruct (N.ltb_spec (LpN P) (idx w + (LpN P + 1))); [split; [reflexivity|lia]|lia].
    - destruct (N.ltb_spec (LpN P) (idx w + 1)); [lia|split; [reflexivity|lia]]. }
  split; [exact Hle|]. split; [unfold stOf; lia|]. split; [|split; [|exact (proj1 Hrh)]].
  - rewrite (UO_psi P _ Hle), N2Nat.id. pose proof (psi_t1 P (stOf P hb (idx w))) as E1.
    pose proof (stOf_psi_G P hb w HG HL H1) as E2. lia.
  - unfold blkS. rewrite (proj2 Hrh). exact Hb.
Qed.
Lemma cost4 P s : 1 <= P -> 1 <= s <= 2 * Lp P -> NF (blkS P s) -> snd (rnd (blkS P s)) = true ->
  UO P t1 (s - 1) = (UO P t1 s - 4)%Z.
Proof.
  intros HP Hs HN He.
  destruct (lin3d18_frame.UO_step P t1 s (or_intror eq_refl) Hs) as (c & Ec & _ & R).
  rewrite (phiO_blkS P s HP ltac:(lia) HN) in R.
  pose proof (bridge [hdd (hbS P s)] (blkS P s) t1 (hdd_le _) (or_intror eq_refl)) as B.
  change (2 :: hdd (hbS P s) :: dg (blkS P s) ++ [0]) with (2 :: [hdd (hbS P s)] ++ dg (blkS P s) ++ [0]) in R.
  rewrite B in R. destruct (rnd (blkS P s)) as [[w' cc] e]. cbn [snd] in He. subst e.
  assert (E4 : c = 4) by congruence. lia.
Qed.
Theorem LandOK_word P hb X Lam : 1 <= P -> okG X -> (1 <= idx X)%N -> NF X -> length X = P -> snd (rnd X) = true ->
  (Ev X + Kc (FO P t1) (regN hb) + 1 + cO P 0)%Z = Lam ->
  LandOK P Lam /\
  forall s', 1 <= s' <= 2 * Lp P -> UO P t1 s' = Lam -> UO P t1 (s' - 1) = (Lam - 4)%Z ->
    s' = N.to_nat (stOf P hb (idx X)) /\ blkS P s' = X /\ hbS P s' = hb.
Proof.
  intros HP HG H1 HN HL He EL.
  destruct (UO_word P hb X HG HL H1) as (Hle & Hge & EU & EB & EH).
  set (s0 := N.to_nat (stOf P hb (idx X))) in *. rewrite EL in EU.
  assert (HN0 : NF (blkS P s0)) by (rewrite EB; exact HN).
  assert (E4 : UO P t1 (s0 - 1) = (Lam - 4)%Z).
  { rewrite (cost4 P s0 HP ltac:(lia) HN0 ltac:(rewrite EB; exact He)). lia. }
  split; [exact (LandOK_of P Lam s0 ltac:(lia) EU E4 HN0)|].
  intros s' Hs' A B. rewrite (land_unique P Lam s' s0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A B EU E4).
  split; [reflexivity|]. split; [exact EB|exact EH].
Qed.
