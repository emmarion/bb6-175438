From L3 Require lin3c3_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3r_count lin3t_round lin3t_count lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d18_frame.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma mk1_cells W K g Y : sweepE [3] W = End (2 :: K) -> g <= 3 -> mk1 (Tp :: T1 :: W) g = Some (Y, t1, 4) ->
  rl Y = rl (Tp :: T1 :: W) + g + 7.
Proof.
  intros Hs Hg HM.
  pose proof (proj2 (sweepE_cells_aux (length W) W (le_n _) [3]) _ Hs) as HC. cbn [kc] in HC.
  destruct g as [|[|[|[|g]]]]; [| | | |lia]; cbn [mk1] in HM.
  - apply roundT_cells in HM. rewrite rl_app in HM. cbn [rl rtl tlen tc length] in HM |- *. lia.
  - cbn [mcontact] in HM. rewrite Hs in HM. cbn [mend] in HM. apply omap3_inv in HM as [Hw _].
    pose proof (walk_cells _ _ _ Hw (rep_sPO _ _)) as H. rewrite rl_app, rl_rep in H. cbn [rl rtl kc] in *. lia.
  - cbn [mcontact] in HM. rewrite Hs in HM. destruct K as [|s K]; cbn [mend] in HM; [discriminate|].
    apply omap3_inv in HM as [Hw _].
    assert (HS : sPO [T1]) by (eexists; left; reflexivity).
    pose proof (walk_cells _ _ _ Hw HS) as H. cbn [rl rtl kc] in *. lia.
  - cbn [mcontact] in HM. rewrite Hs in HM. destruct K as [|s K]; cbn [mend] in HM; [discriminate|].
    apply omap3_inv in HM as [Hw _].
    pose proof (walk_cells _ _ _ Hw (rep_sPO _ _)) as H. rewrite rl_app, rl_rep in H. cbn [rl rtl kc] in *. lia.
Qed.
Lemma ndig_phiO P s : ndig (enc (phiO P s)) = mdig (FO P t1).
Proof. rewrite ndig_enc, len_phiO. reflexivity. Qed.
Theorem Ul_contact P X Y g :
  ndig X = mdig (FO P t1) -> QT Y t1 = shiftq (dq1 g) (QT (X ++ [T0; T0]) t1) -> rl Y = rl X + g + 7 ->
  Ul (FO (S P) t1) Y t1 = (4 * Ul (FO P t1) X t1 + beta (FO P t1) + dq1 g - Z.of_nat g - 1)%Z.
Proof.
  intros Hn HQ HR.
  pose proof (kappa_ident_t1 (FO P t1) X ltac:(exists P; right; reflexivity) Hn) as HK. cbn [up] in HK.
  unfold Ul in *. rewrite HQ. unfold shiftq. cbn [fst]. rewrite rl_app in HK. cbn [rl rtl tlen tc length] in *.
  rewrite HR. lia.
Qed.
Definition Vreg (P n s : nat) : Z := (Z.of_nat (n + 4) + Z.of_nat (cellsF (FO P t1) s) + UO P t1 s)%Z.
Definition M1pos (P n s g : nat) : Z := (Z.of_nat (n + 4) + Z.of_nat (cellsF (FO P t1) s) + Z.of_nat g)%Z.
Definition gterm (g : nat) : Z := (3 + 3 * Z.of_nat g + dq1 g)%Z.
Lemma cellsFO P T s : cellsF (FO P T) s = rl (enc (phiO P s)) + tlen T.
Proof. reflexivity. Qed.
Lemma phiO_top P s : exists E, phiO P s = 2 :: E ++ [0].
Proof.
  unfold phiO. destruct (s =? 0); [|destruct (s <=? Lp P)].
  - exists (2 :: dg (blk P (Lp P - 1))). reflexivity.
  - exists (1 :: dg (blk P (s - 1))). reflexivity.
  - exists (0 :: dg (blk P (s - Lp P - 1))). reflexivity.
Qed.
Lemma contact_end P s Y c : roundT (enc (phiO P s)) t1 = Some (Y, t1, c) -> c <> 0 ->
  exists W K, enc (phiO P s) = Tp :: T1 :: W /\ sweepE [3] W = End (2 :: K).
Proof.
  intros HR Hc. destruct (phiO_top P s) as [E HE]. rewrite HE in HR |- *.
  change (enc (2 :: E ++ [0])) with (Tp :: T1 :: enc (E ++ [0])) in HR |- *.
  cbn [roundT] in HR. destruct (sweepE [3] (enc (E ++ [0]))) as [K W' | K |] eqn:Hs.
  - destruct (walk K W'); inversion HR; subst. contradiction.
  - destruct (lin3c3_train.end_top2 E K Hs) as [K0 ->]. exists (enc (E ++ [0])), K0. split; [reflexivity | exact Hs].
  - discriminate.
Qed.
