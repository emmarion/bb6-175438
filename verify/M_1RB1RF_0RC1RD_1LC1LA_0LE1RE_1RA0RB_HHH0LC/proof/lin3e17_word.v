From L3 Require Import b2_to_s3_walk e9_to_e16_pi r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3r19_jump lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Theorem wround U w T l n r : Forall (fun x => (x <= 1)%nat) U -> T = tE \/ T = t1 ->
  forall w' c e, rnd w = (w', c, e) ->
  cfgR l n (enc ((2 :: U) ++ dg w ++ [0])%nat) (tc T *> [S0]^^(if e then 4 else 0)%nat *> r) -[tm]->+
  cfgR l (3 + n) (enc (addLast c (2 :: U)%nat ++ dg w' ++ [0%nat])) (tc T *> r).
Proof.
  intros HU HT w' c e E. pose proof (bridge U w T HU HT) as HB. rewrite E in HB.
  exact (roundT_sound _ _ _ _ _ l n r HB).
Qed.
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
Lemma reg_phi P hb w : okG w -> length w = P -> 1 <= idx w ->
  enc (fst (phiFN (FO P t1) (stOf P hb (idx w)))) = reg hb w /\ snd (phiFN (FO P t1) (stOf P hb (idx w))) = t1.
Proof.
  intros Hok Hl H1. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  split; [|exact (proj2 (phiFN_O P _))]. rewrite (stOf_phi P hb (idx w) Hlt H1), Hb. reflexivity.
Qed.
Lemma lpow_split (a b : N) (r : side) : a <= b ->
  [S0]^^(N.to_nat b) *> r = [S0]^^(N.to_nat a) *> [S0]^^(N.to_nat (b - a)) *> r.
Proof.
  intro H. replace (N.to_nat b) with (N.to_nat a + N.to_nat (b - a))%nat by lia.
  rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
(* A B followed by a marked D needs a second round at the marker.
   It gains three fewer cells in the register and leaves those same
   three cells on the left. *)
Inductive LandingEnd : list ps -> list ps -> Prop :=
  | EndDigit y : nfz y = true -> LandingEnd [y] [pinc y; pB]
  | EndA : LandingEnd [pA; pDp] [pB; pB; pB]
  | EndB : LandingEnd [pB; pDp] [pC; pB; pB].

Lemma end_contact hb u v w H l n rr : NF u -> LandingEnd v w -> 4 <= H ->
  exists k, N.of_nat k + cellsW w = cellsW v + 6 /\
    cfgR l n (reg hb (u ++ v)) (tc t1 *> [S0]^^2 *> [S1]^^6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->+
    cfgR l (k+n) (reg hb (u ++ w)) (tc t1 *> [S0]^^(N.to_nat (H-4)) *> rr).
Proof.
  intros Hu E HH. rewrite (lpow_split 4 H) by exact HH.
  assert (B : ~ In pBp (u ++ v)).
  { rewrite in_app_iff. intros [X|X]; [exact (NF_noBp u Hu X)|].
    destruct E as [y F| |]; [destruct y; try discriminate| |]; cbn in X; intuition congruence. }
  set (r := [S0]^^(N.to_nat (H-4)) *> rr).
  pose proof (wcontact [hdd hb] (u ++ v) l n r (hdd_le hb) B) as R.
  rewrite <- app_assoc in R.
  destruct E as [y F| |].
  - exists 3%nat. split; [destruct y; try discriminate; reflexivity|].
    apply (R (u ++ [pinc y; pB]) false true).
    apply (rndc_NF_nc u Hu). destruct y; try discriminate; reflexivity.
  - exists 3%nat. split; [reflexivity|].
    exact (R _ _ _ (rndc_NF_nc u Hu [pA; pDp; pDp] true [pB; pB; pB] true eq_refl)).
  - exists 6%nat. split; [reflexivity|]. eapply progress_trans.
    + exact (R _ _ _ (rndc_NF_nc u Hu [pB; pDp; pDp] true [pBp; pB; pB] true eq_refl)).
    + exact (wround [hdd hb] (u ++ [pBp; pB; pB]) t1 l (3+n) r (hdd_le hb)
               (or_intror eq_refl) _ _ _ (rndc_NF_nc u Hu [pBp; pB; pB] true [pC; pB; pB] false eq_refl)).
Qed.
(* A jump is measured from the actual head on each side. For a positive
   debit the order follows from monotonicity. A zero debit needs the
   order explicitly, since two successive rounds can have equal value. *)
Theorem wjump_heads P a b w X D G :
  okG w -> okG X -> length w = P -> length X = P -> 1 <= idx w -> 1 <= idx X ->
  (Ev w + Kc (FO P t1) (regN a) - (Ev X + Kc (FO P t1) (regN b)) = Z.of_N D)%Z ->
  (D = 0 -> stOf P b (idx X) <= stOf P a (idx w)) -> D <= G ->
  exists d, stOf P a (idx w) = stOf P b (idx X) + d /\
  3 * d + cellsW X + regN b = cellsW w + D + regN a /\
  forall l n r, cfgR l n (reg a w) (tc t1 *> [S0]^^(N.to_nat G) *> r) -[tm]->*
    cfgR l (3 * N.to_nat d + n) (reg b X)
      (tc t1 *> [S0]^^(N.to_nat (G - D)) *> r).
Proof.
  intros Hw HX Lw LX H1 H1X HE HD HG.
  set (F := FO P t1). assert (HF : famOK F) by (right; reflexivity).
  destruct (okG_blk w Hw) as (Fw & Hlt & _). rewrite Lw in Hlt.
  destruct (okG_blk X HX) as (FX & HltX & _). rewrite LX in HltX.
  destruct (stOf_spec P a (idx w) Hlt H1) as (_ & _ & _ & Hm).
  destruct (stOf_spec P b (idx X) HltX H1X) as (_ & _ & _ & HmX).
  pose proof (stOf_psi_G P a w Hw Lw H1) as Pw. pose proof (stOf_psi_G P b X HX LX H1X) as PX.
  fold F in Pw, PX, HE.
  set (i := stOf P a (idx w)) in *. set (j := stOf P b (idx X)) in *.
  assert (Hle : j <= i).
  { destruct (N.le_gt_cases j i) as [|Hgt]; [assumption|].
    pose proof (psi_mono F j (j - i) HF HmX ltac:(lia)) as Hmono.
    replace (j - (j - i)) with i in Hmono by lia. apply HD. lia. }
  exists (i - j). split; [lia|]. split.
  { pose proof (idx3 w Fw) as W. rewrite Lw in W.
    pose proof (idx3 X FX) as Y. rewrite LX in Y.
    unfold i, j, stOf, F, Kc in *. lia. }
  intros l n r.
  assert (Esk : i - (i - j) = j) by lia.
  pose proof (used_psi F i (i - j) HF Hm ltac:(lia)) as Hu. rewrite Esk in Hu.
  assert (Hused : usedFN F i (i - j) = D) by lia.
  destruct (phi_jump_N F i (i - j) G l n r HF Hm ltac:(lia) ltac:(lia)) as (t & _ & Rj).
  rewrite Esk, Hused in Rj.
  destruct (reg_phi P a w Hw Lw H1) as [E1 E2]. destruct (reg_phi P b X HX LX H1X) as [E3 E4].
  fold F in E1, E2, E3, E4. fold i in E1, E2. fold j in E3, E4. rewrite E1, E2, E3, E4 in Rj.
  apply multistep_evstep_iff. exists t. exact Rj.
Qed.
Lemma idx_cons x v : nfz x = true -> fex v <= valW v -> idx (x :: v) = offp x (LpN (length v)) + idx v.
Proof. intros Hx Hf. unfold idx. cbn [valW fex]. rewrite Hx. lia. Qed.
Lemma okG_fex w : okG w -> fex w <= valW w.
Proof. intro H. exact (proj1 (okG_blk w H)). Qed.

(* A landing adds one digit. Only the suffix has to be checked:
   the unchanged prefix multiplies its contribution to Ev by four. *)
Lemma landing_suffix u v w : NF u -> okG (u ++ v) ->
  length w = S (length v) -> slack_le (okGS v) (okGS w) -> Ev w = (4 * Ev v - 8)%Z ->
  okG (u ++ w) /\ length (u ++ w) = S (length (u ++ v)) /\
  Ev (u ++ w) = (4 * Ev (u ++ v) - 8)%Z.
Proof.
  intros F H L M V. split; [exact (okG_swap u v w F H M)|].
  split; [rewrite !length_app; lia|].
  rewrite !(Ev_app u) by exact F. rewrite V, L, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
