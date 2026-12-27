(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb c6_to_m1_ucert d20_to_d39_inst
 d26_to_e65_const d27_to_e65_tail d28_to_d44_partial d2_to_d9_t1 d40_to_r20_jumpc e16_to_e16_chk e22_to_e55_even e3_to_e25_win5 e4_to_scout1_wlift.
From L3 Require lin3e25_win.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e56_memo.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3d24_leftend lin3d38_level0 lin3s2_level0
 lin3s3_ret lin3s4_sim lin3e4_loc lin3e4_memo lin3c3_marker lin3e23_body lin3e23_seq lin3e25_win lin3e25_win5 lin3e25_body List Arith Lia NArith
 ZArith Bool ListNotations.
Definition startW (Tk : list N) : list run := preB ++ retV Tk [].
Definition lmL (Tk : list N) : list run := (S0, 2%N) :: (S1, 2%N) :: stackN Tk ++ KAR.
Definition DgF (P : nat) : list nat := lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2).
Definition memW (P : nat) : list run := rle_cells (S0 :: flat (enc (DgF P)) ++ tc t1).
Lemma retV_den Tk : forall V r, den (retV Tk V) r = retS (map N.to_nat Tk) (den V r).
Proof.
  induction Tk as [|t Tk IH]; intros V r; [reflexivity|].
  cbn [retV map retS]. rewrite IH, !pushm_den.
  replace (N.to_nat (t - 2)) with (N.to_nat t - 2) by lia. reflexivity.
Qed.
Lemma startW_den Tk V : denote (C, LL0, S1, startW Tk ++ V) = Barr0 (retS (map N.to_nat Tk) (den V 0inf)).
Proof.
  unfold startW. rewrite <- app_assoc, <- barr0_den, den_app, retV_den. reflexivity.
Qed.
Lemma strip_self A : forall T, strip A (A ++ T) = Some T.
Proof.
  induction A as [|[b n] A IH]; intro T; [reflexivity|].
  cbn [app strip]. rewrite N.eqb_refl. destruct b; cbn [sym_eqb andb]; apply IH.
Qed.
Lemma left_split_lmL Tk : left_split (lmL Tk) = Some (2%N, stackN Tk ++ KAR).
Proof. reflexivity. Qed.
Lemma member_end P Tk T : lin3s2_train.memOK P (DgF P) = true ->
  denote (C, lmL Tk, S1, memW P ++ T) =
  cfgR (ls 0inf (map N.to_nat Tk ++ KA)) 2 (enc (phiO P (lin3d44_partial.fresh P))) (tc t1 *> den T 0inf).
Proof.
  intro H. exact (member_cfg (lmL Tk) (memW P ++ T) Tk (DgF P) P T (left_split_lmL Tk) H (strip_self _ T)).
Qed.
Lemma den_S0 a Xs : den ((S0, a) :: Xs) 0inf = [S0]^^(N.to_nat a) *> den Xs 0inf.
Proof. reflexivity. Qed.
Import lin3e3_memo.
Lemma ret2K_wloc : WLoc lin3e46_kern.try_ret2K.
Proof. intros c c' k H. rewrite lin3e46_kern.try_ret2K_eq in H. exact (ret2_wloc c c' k H). Qed.
Lemma move6_wloc : WLoc lin3d1_sim6.move6.
Proof.
  intros [[[q LL] s] RR] [[[q' LL'] s'] RR'] k H X. destruct (lin3d1_sim6.move6_sound _ _ _ H (den X 0inf)) as (t & Ht & R).
  exists t. cbn [lin3s11_tape.appR]. rewrite !denote_eq, !den_app. rewrite !lin3d1_sim6.denoteF_eq in R. split; [lia|exact R].
Qed.
(* the rules of a script; 1 is the small move, any code not named is a run already known *)
Definition ruleW (tbl : list ecert) (j : N) : mac :=
 (if j =? 0 then lin3e46_kern.try_ret2K
  else if j =? 1 then lin3d1_sim6.move6
  else if j =? 3 then gV (lin3s10_lm.try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG
  else if j =? 4 then gV lin3s10_lm.try_bcovf_v bcovfG
  else if j =? 8 then gV lin3s10_lm.try_death3_v deathG
  else if j =? 9 then gV lin3s13_reent.try_aend4_vF13 aendG
  else if j =? 10 then orM lin3s2_level0.try_L0B lin3s2_level0.try_L0A
  else if j =? 11 then lin3s2_ax.try_AX
  else if j =? 13 then gV lin3s13_konst.try_train_v13 trainG
  else if j =? 19 then ifM identG lin3s4_ident.try_ident
  else memoL tbl)%N.
Lemma ruleW_wloc tbl : Forall MemoOK tbl -> forall j, WLoc (ruleW tbl j).
Proof.
  intros H j. unfold ruleW. repeat match goal with |- WLoc (if ?b then _ else _) => destruct b end.
  - exact ret2K_wloc.
  - exact move6_wloc.
  - exact child_wloc.
  - exact bcovf_wloc.
  - exact death_wloc.
  - exact aend_wloc.
  - exact L0_wloc.
  - exact AX_wloc.
  - exact train_wloc.
  - exact ident_wloc.
  - exact (memoL_wloc tbl H).
Qed.
(* a script lists rules with the number of times each is used *)
Definition runE (tbl : list ecert) (sc : list (N * nat)) (nz : nat) (e : ecert) : bool :=
  winG (ruleW tbl) (flat_map (fun p => repeat (fst p) (snd p)) sc) nz (eg e) (eq_ e) (eL e) (es e) (eW e) (eq' e) (eL' e) (es' e) (eW' e) (eg' e).
Lemma runE_run tbl sc nz e : Forall MemoOK tbl -> runE tbl sc nz e = true -> forall G X, (eg e <= G)%N ->
  denote (eq_ e, eL e, es e, eW e ++ (S0, G) :: X) -[tm]->* denote (eq' e, eL' e, es' e, eW' e ++ (S0, (eg' e + (G - eg e))%N) :: X).
Proof. intros Ht H. exact (win_runG (ruleW tbl) (ruleW_wloc tbl Ht) _ _ _ _ _ _ _ _ _ _ _ _ H). Qed.
Lemma runE_ok tbl sc nz e : Forall MemoOK tbl -> runE tbl sc nz e = true -> ek e = 0%N -> MemoOK e.
Proof.
  intros Ht H Hk X. pose proof (runE_run tbl sc nz e Ht H (eg e) X (N.le_refl _)) as R.
  replace (eg' e + (eg e - eg e))%N with (eg' e) in R by lia.
  apply multistep_evstep_iff in R. destruct R as [t R]. exists t. split; [rewrite Hk; apply Nat.le_0_l|exact R].
Qed.
Section Chk.
Variables (tbl : list ecert) (p : nat) (c : cst) (gA0 gB0 NA : Z) (TkA TkB : list N) (gSB gSA : N) (scB scA : list (N * nat)) (nz : nat).
Local Notation KAc := (map N.to_nat TkA).
Local Notation KBc := (map N.to_nat TkB).
Local Notation gAn := (Z.to_nat gA0).
Local Notation gBn := (Z.to_nat gB0).
Definition certB : ecert := ECert C LL0 S1 (startW TkA) gSB C (lmL TkB) S1 (memW p) (Z.to_N gB0) 0.
Definition certA : ecert :=
  ECert C LL0 S1 (startW TkB) gSA C (lmL TkA) S1 (memW (S p) ++ [(S0, Z.to_N gA0); (S1, 6%N)]) gSA 0.
Definition runB : bool := lin3s2_train.memOK p (DgF p) && runE tbl scB nz certB.
Definition runA : bool := lin3s2_train.memOK (S p) (DgF (S p)) && runE tbl scA nz certA.
Definition numB : bool :=
  (1 <=? p)%nat && (0 <=? gA0)%Z && (0 <=? gB0)%Z && cstOK p c &&
  (1 <=? WA p - cCA c - 3 * zA p c gA0 gB0 0)%Z && (WA p - cCA c - 3 * zA p c gA0 gB0 0 =? Z.of_N gSB)%Z &&
  (gB0 <=? Z.of_N gSB)%Z && (Z.of_N gSA <=? NA)%Z.
Definition memoChkT : bool :=
  forallb (N.leb 2) TkA && forallb (N.leb 2) TkB && numB && runB && runA.
Definition MemoSt : Prop :=
  Forall (le 2) KAc /\ Forall (le 2) KBc /\
  MemoAf p KAc KBc gAn (Z.to_nat NA) /\
  (forall NB, MemoBf p KAc KBc gAn gBn NB) /\
  (forall NB0, N.to_nat gSB <= NB0 -> MemoB0f p KAc KBc gAn gBn NB0).
Hypothesis Htbl : Forall MemoOK tbl.
Theorem memB_runG : runB = true -> forall G X, (gSB <= G)%N ->
  Barr0 (retS KAc ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p)))
       (tc t1 *> [S0]^^(N.to_nat (Z.to_N gB0 + (G - gSB))) *> den X 0inf).
Proof using Htbl.
  unfold runB. intros H G X HG. apply andb_prop in H as [HM HW].
  pose proof (runE_run tbl scB nz certB Htbl HW G X HG) as R. cbn [certB eq_ eL es eW eg eq' eL' es' eW' eg'] in R.
  rewrite startW_den, den_S0 in R.
  rewrite (member_end p TkB _ HM), den_S0 in R.
  exact R.
Qed.
Theorem memA_runG : runA = true -> forall G X, (gSA <= G)%N ->
  Barr0 (retS KBc ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
       (tc t1 *> [S0]^^(N.to_nat (Z.to_N gA0)) *> mk6 *> [S0]^^(N.to_nat G) *> den X 0inf).
Proof using Htbl.
  unfold runA. intros H G X HG. apply andb_prop in H as [HM HW].
  pose proof (runE_run tbl scA nz certA Htbl HW G X HG) as R. cbn [certA eq_ eL es eW eg eq' eL' es' eW' eg'] in R.
  replace (gSA + (G - gSA))%N with G in R by lia.
  rewrite startW_den, den_S0 in R.
  rewrite <- app_assoc in R.
  rewrite (member_end (S p) TkA _ HM) in R.
  cbn [app] in R. rewrite den_S0 in R.
  exact R.
Qed.
Theorem memoChkT_tab : memoChkT = true -> Forall MemoOK [certB; certA].
Proof using Htbl.
  unfold memoChkT, runB, runA. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  constructor; [|constructor; [|constructor]].
  - eapply runE_ok; [exact Htbl|eassumption|reflexivity].
  - eapply runE_ok; [exact Htbl|eassumption|reflexivity].
Qed.
Lemma memoChk_num : memoChkT = true ->
  1 <= p /\ (0 <= gA0)%Z /\ (0 <= gB0)%Z /\ cstOK p c = true /\ (Z.of_N gSB = WA p - cCA c - 3 * zA p c gA0 gB0 0)%Z /\
  (Z.of_N gSA <= NA)%Z.
Proof.
  unfold memoChkT, numB. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  end.
  repeat split; try assumption; lia.
Qed.
Theorem memoChkT_ok : memoChkT = true -> MemoSt.
Proof using Htbl.
  intro H0. destruct (memoChk_num H0) as (Hp & HgA & HgB & HC & EgS & HNA).
  unfold memoChkT, numB in H0.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  end.
  match goal with H : runB = true |- _ => pose proof (memB_runG H) as RB end.
  match goal with H : runA = true |- _ => pose proof (memA_runG H) as RA end.
  assert (EB : N.to_nat gSB = S (mA p gAn gBn 0)).
  { pose proof (mA0_eq p c gA0 gB0 Hp HgA HgB HC ltac:(assumption)) as E. lia. }
  assert (EgB : N.to_nat (Z.to_N gB0) = gBn) by lia.
  assert (EgA : N.to_nat (Z.to_N gA0) = gAn) by lia.
  assert (HBle : (Z.to_N gB0 <= gSB)%N) by lia.
  unfold MemoSt.
  split; [apply ge2_ok; assumption|]. split; [apply ge2_ok; assumption|].
  split; [|split].
  - apply (memoAf_of p KAc KBc gAn gSA (Z.to_N gA0) RA EgA). lia.
  - intro NB. exact (memoBf_of p KAc KBc gAn gBn gSB (Z.to_N gB0) RB EB EgB NB).
  - intros NB0 Hn0. exact (memoB0f_of p KAc KBc gAn gBn gSB (Z.to_N gB0) RB EB EgB HBle NB0 Hn0).
Qed.
End Chk.
Record Lv := mkLv { lp : nat; lc : cst; lgA : Z; lgB : Z; lNA : Z; lTkA : list N; lTkB : list N; lgSB : N; lgSA : N;
                    lnB : nat; lnA : nat }.
Definition lvChk (scB scA : list (N * nat)) (nz : nat) (tbl : list ecert) (l : Lv) : bool :=
  memoChkT tbl (lp l) (lc l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l) (lgSB l) (lgSA l) scB scA nz.
Definition lvTab (l : Lv) : list ecert :=
  [certB (lp l) (lgB l) (lTkA l) (lTkB l) (lgSB l); certA (lp l) (lgA l) (lTkA l) (lTkB l) (lgSA l)].
Definition lvSt (l : Lv) : Prop := MemoSt (lp l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l) (lgSB l).
Theorem lvChk_ok scB scA nz tbl l : Forall MemoOK tbl -> lvChk scB scA nz tbl l = true -> lvSt l /\ Forall MemoOK (lvTab l).
Proof.
  intros Ht H. split.
  - exact (memoChkT_ok tbl _ _ _ _ _ _ _ _ _ _ _ nz Ht H).
  - exact (memoChkT_tab tbl _ _ _ _ _ _ _ _ _ _ _ nz Ht H).
Qed.
Definition lvNum (l : Lv) : Prop :=
  1 <= lp l /\ (0 <= lgA l)%Z /\ (0 <= lgB l)%Z /\ cstOK (lp l) (lc l) = true /\
  (Z.of_N (lgSB l) = WA (lp l) - cCA (lc l) - 3 * zA (lp l) (lc l) (lgA l) (lgB l) 0)%Z /\ (Z.of_N (lgSA l) <= lNA l)%Z.
End lin3e56_memo.

Module lin3e65_use.
Import lin3k_phi lin3d16_seeds lin3d25_comp lin3m1_shed lin3d26_hand lin3d27_levels lin3e4_memo lin3e56_memo lin3e65_tail lin3e3_memo.
Section Use.
Definition tokB1Z (m : nat) : Z := (2 ^ muZ (pk (S m)) - 240 * Z.of_nat (Lp m) - 150)%Z.
Lemma tokB1_val m : Z.of_nat (tokB1 m) = tokB1Z m.
Proof.
  unfold tokB1, tokB1Z, mS.
  pose proof (wk_room (S m) ltac:(lia)) as Hw. replace (S m - 1)%nat with m in Hw by lia.
  pose proof (six_Lp (pk (S m))) as H6.
  unfold wk in *. lia.
Qed.
End Use.
End lin3e65_use.

Module lin3e57_ev.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_lock
 lin3d20_noexit lin3d25_comp lin3d25_train lin3d26_debris lin3d44_partial lin3d27_death lin3d28_dd lin3d24_leftend lin3d38_level0 lin3m1_shed
 lin3e23_body.
Theorem child_die p s (y : Z) G K1 n R : 1 <= p -> s <= 2 * Lp (S p) -> Forall (le 2) K1 ->
  Z.of_nat G = (UO (S p) t1 s + y)%Z -> (0 <= Uout p + y - Kturn p)%Z -> (Kd p <= y - Kturn p)%Z ->
  cfgR (ls 0inf (K1 ++ KA)) n (enc (phiO (S p) s)) (tc t1 *> [S0]^^G *> R) -[tm]->+
  Barr0 (retS K1 ([S0]^^(S (mS s n)) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(Z.to_nat (y - Kturn p - Kd p)) *> R))).
Proof.
  intros Hp Hs HK HG Hh HKd.
  set (h := Z.to_nat (Uout p + y - Kturn p)).
  pose proof (shed_x p s y G h (ls 0inf (K1 ++ KA)) n R Hp Hs HG ltac:(unfold h; lia)) as W1.
  pose proof (death_walk p 0inf [] (K1 ++ KA) [mS s n] 2 h R Hp (Forall_nil _) ltac:(unfold h; lia)) as W2.
  cbn [app] in W2.
  assert (EW : wlist [mS s n] p 2 = mS s n :: Mdeath p 2) by reflexivity.
  rewrite EW in W2. cbn [hd tl lin3w_episodes.fw] in W2.
  rewrite (rs_tl0_rep 6) in W2. change lin3d27_death.Ddeath with Dd in W2. rewrite death_tail in W2.
  replace (Z.to_nat (Z.of_nat h - Uout p - Kd p)) with (Z.to_nat (y - Kturn p - Kd p)) in W2 by (unfold h; lia).
  set (Y := trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(Z.to_nat (y - Kturn p - Kd p)) *> R)) in *.
  pose proof (ret_run K1 (repeat Tp (S (mS s n))) ([S0] *> Y) HK eq_refl) as W3. rewrite rs_tl0_rep in W3.
  assert (E0 : [S0]^^(mS s n) *> [S0] *> Y = [S0]^^(S (mS s n)) *> Y).
  { change ([S0] *> Y) with (S0 >> Y). rewrite lin3w_episodes.zeros_snoc'. reflexivity. }
  rewrite E0 in W3.
  eapply progress_trans; [exact W1|].
  eapply progress_trans; [exact W2|].
  exact W3.
Qed.
Theorem child_comp1 P (e : Z) s0 n s G H h l0 r : 2 <= P -> s0 <= 2 * Lp P -> (e <= - Tthr P)%Z -> (e mod 4 = 1)%Z ->
  1 <= s <= 2 * Lp P -> UO P t1 s = (1 - e)%Z -> UO P t1 (s - 1) = (- 3 - e)%Z -> lin3d20_noexit.C1at (phiO P (s - 1)) ->
  Z.of_nat G = (UO P t1 s0 + e)%Z -> Z.of_nat H = Hblank P e 1 h ->
  exists m, (Z.of_nat (m + 4) = Vreg P n s0 - 3 * e + Fc P + 24)%Z /\
    cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (ls l0 [2; 3 + m]) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros HP Hs0 Hc Hm4 Hs HU1 HU0 HC1 HG HH.
  assert (Hneg : (e < 0)%Z) by (unfold Tthr, lin3d14_kappa.e in Hc; lia).
  destruct (first_contact P t1 s0 e (or_intror eq_refl) Hs0 Hneg ltac:(lia)) as (s' & Hs' & Hg & HU1' & HR).
  destruct (Ul_phiO_mod4 P t1 s' (or_intror eq_refl) ltac:(lia)) as [k Hk].
  assert (HUs' : UO P t1 s' = (1 - e)%Z).
  { assert (E4 : ((UO P t1 s' + e) mod 4 = 1)%Z).
    { rewrite Hk. rewrite Z.add_comm, <- Z.add_mod_idemp_r by lia.
      replace (4 * Z.of_nat k mod 4)%Z with 0%Z by (rewrite Z.mul_comm, Z.mod_mul by lia; reflexivity).
      rewrite Z.add_0_r. exact Hm4. }
    assert (E1 : (UO P t1 s' + e = 1)%Z).
    { rewrite Z.mod_small in E4 by lia. exact E4. }
    lia. }
  assert (Es : s' = s).
  { apply (contact_unique P s' s (1 - e)); try (clear - HU0 HU1 HU1' HUs' Hg Hs Hs' Hs0;lia). }
  subst s'.
  assert (HT : (Tthr P + 1 <= UO P t1 s)%Z) by lia.
  assert (Hused : Z.of_nat (usedF (FO P t1) s0 (s0 - s)) = (UO P t1 s0 - UO P t1 s)%Z)
    by (rewrite usedF_UO by (clear - Hg Hs Hs0;lia); replace (s0 - (s0 - s)) with s by (clear - Hg Hs Hs';lia); reflexivity).
  destruct (gap1_C1_reentry P s HP ltac:(lia) HT HR HC1) as (E & a & N & s2 & u & Ha & HE & _ & Hs2 & HI).
  pose proof (lin3d9_t1.t1_g1_out (enc (phiO P s)) _ E a HR ltac:(rewrite HE; reflexivity) Ha) as HM.
  destruct (comp_law_exact P s 1 l0 (3 * (s0 - s) + n) _ N s2 u h r ltac:(clear - HP Hg;lia) ltac:(clear - Hg Hs Hs';lia) ltac:(clear - Hg;lia) HR
              ltac:(exact HM) HI ltac:(clear - Hg Hs2;lia)) as (H' & HH' & Hrun & Hlaw).
  assert (HV := Vreg_jump P n s0 s ltac:(lia) Hs0).
  exists (3 + (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n))))).
  split.
  { assert (Hd : (M1pos P (3 * (s0 - s) + n) s 1 - Vreg P (3 * (s0 - s) + n) s = 1 - UO P t1 s)%Z)
      by (unfold M1pos, Vreg; lia).
    rewrite Hd, HV in Hlaw. change (gterm 1) with 24%Z in Hlaw.
    revert Hlaw HU1. generalize (Vreg P n s0) (Fc P) (UO P t1 s). intros V F U Hlaw HU. lia. }
  assert (EG : G = usedF (FO P t1) s0 (s0 - s) + 1) by lia. subst G.
  assert (EH : H' = H) by (rewrite HU1 in HH'; replace (Z.of_nat 1 - (1 - e))%Z with e in HH' by (clear - Hg;lia); (clear - HH HH' Hg;lia)).
  subst H'.
  rewrite <- shed_base_ls. apply jump_then; [lia | lia | exact Hrun].
Qed.
End lin3e57_ev.
