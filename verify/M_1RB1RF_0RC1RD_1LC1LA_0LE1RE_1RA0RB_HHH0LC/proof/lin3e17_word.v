From L3 Require Import b2_to_s3_walk d25_to_s5_absorb e9_to_e16_pi r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e9_unit lin3e15_psi lin3r13_psi lin3r20_round lin3r20_jumpc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma noBp_snoc X : ~ In pBp X -> ~ In pBp (X ++ [pDp]).
Proof. intros H Hi. apply in_app_or in Hi as [Hi|[Hi|[]]]; [exact (H Hi)|discriminate]. Qed.
(* Without pBp the pair scan reaches the end of the register.
   Use the resulting stack both at a contact and on return. *)
Lemma sweep_register U X w c e :
  Forall (fun x => (x<=1)%nat) U -> ~In pBp X -> rndc false X=(w,c,e) ->
  sweepE [3%nat] (enc (U++dg X++[0%nat])) = End (stk ((addLast c (1::U)%nat ++ dg w) ++ [0%nat])).
Proof.
  intros HU HX E. rewrite !enc_app. change [3%nat] with (stk [1%nat]).
  rewrite sw01 by exact HU. cbn [app].
  rewrite (sw_pairs X (1::U)%nat _) by (discriminate || exact HX). rewrite E.
  cbn [enc dt app sweepE]. rewrite stk_snoc. reflexivity.
Qed.
Theorem wcontact U X l n r : Forall (fun x => (x <= 1)%nat) U -> ~ In pBp X ->
  forall w' c e, rnd (X ++ [pDp]) = (w', c, e) ->
  cfgR l n (enc ((2 :: U) ++ dg X ++ [0])%nat) (tc t1 *> [S0]^^2 *> mk6 *> [S0]^^4 *> r) -[tm]->+
  cfgR l (3 + n) (enc (addLast c (2 :: U)%nat ++ dg w' ++ [0%nat])) (tc t1 *> r).
Proof.
  intros HU HX w' c e E.
  pose proof (rndc_carry (X ++ [pDp]) (noBp_snoc X HX)) as Hc. unfold rnd in E. rewrite E in Hc.
  destruct (rndc false (X ++ [pDp])) as [[w1 c1] e1]. destruct Hc as [-> _].
  pose proof (bridge U (X ++ [pDp]) t1 HU (or_intror eq_refl)) as HB. unfold rnd in HB. rewrite E in HB.
  assert (EY : enc ((2 :: U) ++ dg (X ++ [pDp]) ++ [0])%nat =
      Tp :: T1 :: enc (U ++ dg X ++ [0%nat]) ++ [Tp; T1; T0]).
  { rewrite dg_app. cbn [dg pdig]. rewrite !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc. reflexivity. }
  change (enc (2 :: U ++ dg (X ++ [pDp]) ++ [0])%nat) with (enc ((2 :: U) ++ dg (X ++ [pDp]) ++ [0])%nat) in HB.
  rewrite EY in HB.
  destruct (rndc false X) as [[v b] d] eqn:Q.
  rewrite <- (mcontact_t1_g2 _ _ (sweep_register _ _ _ _ _ HU HX Q)) in HB.
  exact (mcontact_sound _ _ _ _ _ _ l n r HB).
Qed.
Lemma rndc_NF_nc u : NF u -> forall v cin v' e, rndc cin v = (v', false, e) -> rndc cin (u ++ v) = (u ++ v', false, e).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v cin v' e E; [exact E|].
  cbn [app]. destruct x; cbn in Hx; try discriminate; cbn [rndc]; rewrite (IH _ _ _ _ E); reflexivity.
Qed.
Lemma NF_noBp u : NF u -> ~ In pBp u.
Proof. intros H Hi. unfold NF in H. rewrite Forall_forall in H. specialize (H _ Hi). discriminate. Qed.
Definition reg (hb : bool) (w : list ps) : list rt := enc ((2 :: [hdd hb]) ++ dg w ++ [0])%nat.
Lemma hdd_le hb : Forall (fun x => (x <= 1)%nat) [hdd hb].
Proof. constructor; [destruct hb; cbn; lia|constructor]. Qed.
Lemma reg_phi P hb w : okG w -> length w = P ->
  enc (fst (phiFN (FO P t1) (stOf P hb (idx w)))) = reg hb w /\ snd (phiFN (FO P t1) (stOf P hb (idx w))) = t1.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  split; [|exact (proj2 (phiFN_O P _))]. rewrite (stOf_phi P hb (idx w) Hlt), Hb. reflexivity.
Qed.
Lemma reg_cells hb w : rl (reg hb w) = (N.to_nat (cellsW w) + 6 * length w + hdd hb + 11)%nat.
Proof.
  unfold reg. rewrite lin3s7_cells.rl_enc_cellsD. cbn [app]. cbn [lin3s5_child.cellsD]. rewrite lin3s7_cells.cellsD_app.
  pose proof (lin3s7_cells.cellsD_dg w). cbn [lin3s5_child.cellsD]. lia.
Qed.
Theorem stOf_psi_G P hb w : okG w -> length w = P -> psi (FO P t1) (stOf P hb (idx w)) = (Ew w + Kc (FO P t1) (regN hb))%Z.
Proof.
  intros K L. destruct (reg_phi P hb w K L) as [A1 A2]. pose proof (reg_cells hb w) as C. rewrite <- A1 in C. pose proof (idx3 w (proj1 (okG_blk w K))) as I. rewrite L in I.
  unfold psi, cellsFN. rewrite A2, C, L. unfold Kc, stOf, offR, baseF. destruct hb; cbn [isOdd levF regN N.eqb Pos.eqb hdd tlen tc length]; lia.
Qed.
Lemma lpow_split (a b : N) (r : side) : a <= b ->
  [S0]^^(N.to_nat b) *> r = [S0]^^(N.to_nat a) *> [S0]^^(N.to_nat (b - a)) *> r.
Proof.
  intro H. replace (N.to_nat b) with (N.to_nat a + N.to_nat (b - a))%nat by lia.
  rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
Lemma okG_fex w : okG w -> fex w <= valW w.
Proof. intro H. exact (proj1 (okG_blk w H)). Qed.

(* A landing adds one digit. Only the suffix has to be checked:
   the unchanged prefix multiplies its contribution to Ew by four. *)
Lemma landing_suffix u v w : NF u -> okG (u ++ v) ->
  length w = S (length v) -> slack_le (okGS v) (okGS w) -> Ew w = (4 * Ew v - 8)%Z ->
  okG (u ++ w) /\ length (u ++ w) = S (length (u ++ v)) /\
  Ew (u ++ w) = (4 * Ew (u ++ v) - 8)%Z.
Proof.
  intros F H L M V. split; [exact (okG_swap u v w F H M)|].
  split; [rewrite !length_app; lia|].
  rewrite !(Ew_free u) by exact F. rewrite V, L, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
