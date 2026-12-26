From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d44_partial lin3e0_fastphi lin3e1b_fastphi2 lin3e5_cyc lin3s2_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3d24_leftend lin3d38_level0 lin3s2_level0 lin3s3_ret lin3s4_sim lin3e4_loc lin3e4_memo lin3c3_marker lin3e23_body lin3e23_seq lin3e25_win lin3e25_win5 lin3e25_body lin3e53_wk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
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
From L3 Require Import lin3e3_memo.
Definition roundK : mac := gV (fun v _ => lin3e5_cyc.roundV v) lin3e5_cyc.roundG.
Definition stepT (tbl : list ecert) : mac := orM (memoL tbl) (orM (wstepK (fun _ => false)) roundK).
Lemma wstepK_wloc g : WLoc (wstepK g).
Proof. intros c c' k H. rewrite wstepK_eq in H. exact (wstep_wloc g c c' k H). Qed.
Lemma stepT_wloc tbl : Forall MemoOK tbl -> WLoc (stepT tbl).
Proof. intro H. exact (orM_wloc _ _ (memoL_wloc tbl H) (orM_wloc _ _ (wstepK_wloc _) lin3e5_cyc.round_wloc)). Qed.
Definition runE (tbl : list ecert) (n nz : nat) (e : ecert) : bool :=
  winG (stepT tbl) n nz (eg e) (eq_ e) (eL e) (es e) (eW e) (eq' e) (eL' e) (es' e) (eW' e) (eg' e).
Lemma runE_run tbl n nz e : Forall MemoOK tbl -> runE tbl n nz e = true -> forall G X, (eg e <= G)%N ->
  denote (eq_ e, eL e, es e, eW e ++ (S0, G) :: X) -[tm]->* denote (eq' e, eL' e, es' e, eW' e ++ (S0, (eg' e + (G - eg e))%N) :: X).
Proof. intros Ht H. exact (win_runG (stepT tbl) (stepT_wloc tbl Ht) _ _ _ _ _ _ _ _ _ _ _ _ H). Qed.
Lemma runE_ok tbl n nz e : Forall MemoOK tbl -> runE tbl n nz e = true -> ek e = 0%N -> MemoOK e.
Proof.
  intros Ht H Hk X. pose proof (runE_run tbl n nz e Ht H (eg e) X (N.le_refl _)) as R.
  replace (eg' e + (eg e - eg e))%N with (eg' e) in R by lia.
  apply multistep_evstep_iff in R. destruct R as [t R]. exists t. split; [rewrite Hk; apply Nat.le_0_l|exact R].
Qed.
Section Chk.
Variables (tbl : list ecert) (p : nat) (c : cst) (gA0 gB0 NA : Z) (TkA TkB : list N) (gSB gSA : N) (nMB nMA nz : nat).
Local Notation KAc := (map N.to_nat TkA).
Local Notation KBc := (map N.to_nat TkB).
Local Notation gAn := (Z.to_nat gA0).
Local Notation gBn := (Z.to_nat gB0).
Definition certB : ecert := ECert C LL0 S1 (startW TkA) gSB C (lmL TkB) S1 (memW p) (Z.to_N gB0) 0.
Definition certA : ecert :=
  ECert C LL0 S1 (startW TkB) gSA C (lmL TkA) S1 (memW (S p) ++ [(S0, Z.to_N gA0); (S1, 6%N)]) gSA 0.
Definition runB : bool := lin3s2_train.memOK p (DgF p) && runE tbl nMB nz certB.
Definition runA : bool := lin3s2_train.memOK (S p) (DgF (S p)) && runE tbl nMA nz certA.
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
  pose proof (runE_run tbl nMB nz certB Htbl HW G X HG) as R. cbn [certB eq_ eL es eW eg eq' eL' es' eW' eg'] in R.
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
  pose proof (runE_run tbl nMA nz certA Htbl HW G X HG) as R. cbn [certA eq_ eL es eW eg eq' eL' es' eW' eg'] in R.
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
Definition lvChk (nz : nat) (tbl : list ecert) (l : Lv) : bool :=
  memoChkT tbl (lp l) (lc l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l) (lgSB l) (lgSA l) (lnB l) (lnA l) nz.
Definition lvTab (l : Lv) : list ecert :=
  [certB (lp l) (lgB l) (lTkA l) (lTkB l) (lgSB l); certA (lp l) (lgA l) (lTkA l) (lTkB l) (lgSA l)].
Definition lvSt (l : Lv) : Prop := MemoSt (lp l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l) (lgSB l).
Theorem lvChk_ok nz tbl l : Forall MemoOK tbl -> lvChk nz tbl l = true -> lvSt l /\ Forall MemoOK (lvTab l).
Proof.
  intros Ht H. split.
  - exact (memoChkT_ok tbl _ _ _ _ _ _ _ _ _ _ _ nz Ht H).
  - exact (memoChkT_tab tbl _ _ _ _ _ _ _ _ _ _ _ nz Ht H).
Qed.
Definition lvNum (l : Lv) : Prop :=
  1 <= lp l /\ (0 <= lgA l)%Z /\ (0 <= lgB l)%Z /\ cstOK (lp l) (lc l) = true /\
  (Z.of_N (lgSB l) = WA (lp l) - cCA (lc l) - 3 * zA (lp l) (lc l) (lgA l) (lgB l) 0)%Z /\ (Z.of_N (lgSA l) <= lNA l)%Z.
