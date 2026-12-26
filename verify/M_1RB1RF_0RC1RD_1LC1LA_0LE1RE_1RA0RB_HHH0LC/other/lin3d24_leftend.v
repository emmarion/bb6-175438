From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d20_drift lin3w_episodes.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3c0_closure lin3c7_ovf lin3d1_sim6 lin3d1_cycle.
From Coq Require Import List Arith Lia NArith ZArith.
Import ListNotations.
Ltac nlia := change (@length Sym) with (@length sym) in *; lia.
Definition Frame (c : Q * tape) (w : nat) (r : side) : Prop :=
  exists q W h R, c = (q, (W *> 0inf, h, R *> r)) /\ W <> [] /\ last W S0 = S1 /\ length W + 1 + length R = w.
Fixpoint lsw (K : list nat) : list sym := match K with [] => [] | t :: K' => [S0] ++ [S1]^^t ++ lsw K' end.
Fixpoint Lc (K : list nat) : nat := match K with [] => 0 | t :: K' => S (t + Lc K') end.
Lemma Lc_app A B : Lc (A ++ B) = Lc A + Lc B.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn. rewrite IH. lia. Qed.
Lemma ls_lsw l K : ls l K = lsw K *> l.
Proof. induction K as [|t K IH]; [reflexivity|]. cbn [ls lsw]. rewrite !Str_app_assoc, IH. reflexivity. Qed.
Lemma len_lpow {A} (l : list A) n : length (l ^^ n) = n * length l.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [lpow]. rewrite length_app, IH. lia. Qed.
Lemma len_lsw K : length (lsw K) = Lc K.
Proof.
  induction K as [|t K IH]; [reflexivity|].
  change (lsw (t :: K)) with ([S0] ++ [S1]^^t ++ lsw K). rewrite !length_app, len_lpow, IH. cbn [Lc length]. lia.
Qed.
Lemma lsw_nonnil K t : lsw (K ++ [S t]) <> [].
Proof. intro E. apply (f_equal (@length sym)) in E. rewrite len_lsw, Lc_app in E. cbn in E. lia. Qed.
Lemma last_ones n : last ([S1]^^(S n)) S0 = S1.
Proof. induction n as [|n IH]; [reflexivity|]. change ([S1]^^(S (S n))) with ([S1] ++ [S1]^^(S n)).
  rewrite last_app' by (cbn; discriminate). exact IH. Qed.
Lemma lsw_app A B : lsw (A ++ B) = lsw A ++ lsw B.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn [app lsw]. rewrite IH, !app_assoc. reflexivity. Qed.
Lemma last_lsw K t : last (lsw (K ++ [S t])) S0 = S1.
Proof. rewrite lsw_app. cbn [lsw]. rewrite app_nil_r, last_app' by (cbn; discriminate).
  rewrite last_app' by (cbn; discriminate). apply last_ones. Qed.
Theorem Frame_cfgR K n X (w : list sym) r : (exists K0 t, K = K0 ++ [S t]) \/ (K = [] /\ 1 <= n) ->
  Frame (cfgR (ls 0inf K) n X (w *> r)) (Lc K + n + 4 + length (flat X) + length w) r.
Proof.
  intro HK. rewrite cfgR_eq. unfold base. rewrite ls_lsw.
  exists C, ([S0; S0] ++ [S1]^^n ++ lsw K), S1, ([S0] ++ flat X ++ w). split; [|split; [|split]].
  - cbn [Str_app]. rewrite !Str_app_assoc. reflexivity.
  - discriminate.
  - destruct HK as [(K0 & t & ->) | (-> & Hn)].
    + rewrite !app_assoc, last_app' by apply lsw_nonnil.
      apply last_lsw.
    + cbn [lsw]. rewrite app_nil_r. destruct n as [|n]; [lia|].
      rewrite last_app' by (cbn; discriminate). apply last_ones.
  - rewrite !length_app, len_lpow, len_lsw. cbn. nlia.
Qed.
Theorem Frame_WS K os : (exists K0 t, K = K0 ++ [S t]) -> Frame (WS K os) (Lc K + 3) (objR os).
Proof.
  intros (K0 & t & ->). unfold WS, CHr. rewrite ls_lsw. cbn [rs rc].
  exists C, (lsw (K0 ++ [S t])), S1, [S0; S0]. split; [|split; [|split]].
  - reflexivity.
  - apply lsw_nonnil.
  - apply last_lsw.
  - rewrite len_lsw. cbn. nlia.
Qed.
Definition PT (W : list rt) : Prop := exists W', W = Tp :: W' \/ W = T1 :: W'.
Lemma len_flat_tl0 W : PT W -> length (flat W) = S (length (flat (tl0 W))).
Proof. intros (W' & [-> | ->]); reflexivity. Qed.
Lemma PT_wstep t W : PT (wstep t W).
Proof. unfold wstep. destruct (t - 2) as [|k]; cbn [repeat app]; eexists; [right | left]; reflexivity. Qed.
Lemma len_flat_wstep t W : 2 <= t -> PT W -> length (flat (wstep t W)) = t + 1 + length (flat W).
Proof.
  intros Ht HW.
  assert (E : forall k, length (flat (repeat Tp k)) = k)
    by (induction k as [|k IH]; [reflexivity | unfold flat in *; cbn [repeat flat_map rc app length]; nlia]).
  rewrite (len_flat_tl0 W HW). unfold wstep, flat. rewrite flat_map_app, length_app.
  cbn [flat_map rc app length]. fold (flat (repeat Tp (t - 2))). fold (flat (tl0 W)). rewrite E. nlia.
Qed.
Lemma len_fw A : forall W, Forall (le 2) A -> PT W ->
  length (flat (tl0 (lin3w_episodes.fw A W))) = Lc A + length (flat (tl0 W)).
Proof.
  induction A as [|t A IH]; intros W HA HW; [reflexivity|]. inversion HA as [|? ? Ht HA']; subst.
  change (lin3w_episodes.fw (t :: A) W) with (lin3w_episodes.fw A (wstep t W)).
  rewrite (IH _ HA' (PT_wstep t W)).
  pose proof (len_flat_wstep t W Ht HW) as H1. pose proof (len_flat_tl0 _ (PT_wstep t W)) as H2.
  pose proof (len_flat_tl0 _ HW) as H3. cbn [Lc]. nlia.
Qed.
Theorem cells_tl0_fwp A : Forall (le 2) A -> length (flat (tl0 (fwp A))) = Lc A.
Proof. intro HA. unfold fwp. rewrite (len_fw A [Tp] HA ltac:(exists (@nil rt); left; reflexivity)). cbn. nlia. Qed.
Definition KA := map N.to_nat KA_N.
Definition Aarr (r : side) : Q * tape := denoteF (lm_out [] 156 XP t1 RR0A) (lin3b2_rle.den RRtr r).
Definition Bin (r : side) : Q * tape := denoteF (lm_out [] 156 XP t1 RR0B) ([0]^^(N.to_nat 484302324) *> r).
Definition XAcfg (r : side) : Q * tape := cfgR (ls 0inf KA) (N.to_nat nA) XA (tc tE *> [0]^^6 *> r).
Definition Barr (Atop : list nat) (os : list (nat * obj)) : Q * tape :=
  denoteF (lm_out [] 156 XP t1 RR0B) (rs (tl0 (fwp Atop)) (objR os)).
Definition rl (RR : list run) : nat := N.to_nat (lin3d20_drift.rlenN RR).
Lemma len_flatR RR : length (lin3d20_drift.flatR RR) = rl RR.
Proof. unfold rl. rewrite <- lin3d20_drift.flatR_len. nlia. Qed.
Definition wA : nat := 156 + 4 + length (flat XP) + 1 + rl RR0A + rl RRtr.
Definition wX : nat := Lc KA + N.to_nat nA + 4 + length (flat XA) + 6.
Definition wW (Atop : list nat) : nat := Lc (Atop ++ KA) + 3.
Definition wB (Atop : list nat) : nat := 156 + 4 + length (flat XP) + 1 + rl RR0B + Lc Atop.
Lemma KA_split : exists K0 t, KA = K0 ++ [S t].
Proof.
  exists (map N.to_nat (removelast KA_N)), (N.to_nat 516174179%N). unfold KA.
  assert (E : KA_N = removelast KA_N ++ [516174180%N]) by (vm_compute; reflexivity).
  rewrite E at 1. rewrite map_app. cbn [map]. rewrite <- N2Nat.inj_succ. reflexivity.
Qed.
Theorem Frame_Aarr r : Frame (Aarr r) wA r.
Proof.
  unfold Aarr. rewrite lm_out_denF. cbn [lin3b2_rle.den]. rewrite !lin3d20_drift.den_flat.
  rewrite <- !Str_app_assoc, <- !app_assoc. change 0inf with (ls 0inf []).
  replace wA with (Lc [] + N.to_nat 156 + 4 + length (flat XP) + length (tc t1 ++ lin3d20_drift.flatR RR0A ++ lin3d20_drift.flatR RRtr)).
  - apply (Frame_cfgR [] (N.to_nat 156) XP (tc t1 ++ lin3d20_drift.flatR RR0A ++ lin3d20_drift.flatR RRtr) r). right. split; [reflexivity | cbn; nlia].
  - rewrite !length_app, !len_flatR. unfold wA. cbn [Lc tc length]. nlia.
Qed.
Theorem Frame_XA r : Frame (XAcfg r) wX r.
Proof.
  unfold XAcfg. rewrite <- !Str_app_assoc.
  replace wX with (Lc KA + N.to_nat nA + 4 + length (flat XA) + length (tc tE ++ [0]^^6)).
  - apply (Frame_cfgR KA (N.to_nat nA) XA (tc tE ++ [0]^^6) r). left. exact KA_split.
  - rewrite length_app, len_lpow. unfold wX. cbn. nlia.
Qed.
Theorem Frame_WS_KA Atop os : Frame (WS (Atop ++ KA) os) (wW Atop) (objR os).
Proof.
  unfold wW. apply Frame_WS. destruct KA_split as (K0 & t & E). exists (Atop ++ K0), t.
  rewrite E, app_assoc. reflexivity.
Qed.
Theorem Frame_Barr Atop os : Forall (le 2) Atop -> Frame (Barr Atop os) (wB Atop) (objR os).
Proof.
  intro HA. unfold Barr. rewrite lm_out_denF. cbn [lin3b2_rle.den]. rewrite lin3d20_drift.den_flat, rs_flat.
  rewrite <- !Str_app_assoc, <- !app_assoc. change 0inf with (ls 0inf []).
  replace (wB Atop) with (Lc [] + N.to_nat 156 + 4 + length (flat XP) +
                          length (tc t1 ++ lin3d20_drift.flatR RR0B ++ flat (tl0 (fwp Atop)))).
  - apply (Frame_cfgR [] (N.to_nat 156) XP (tc t1 ++ lin3d20_drift.flatR RR0B ++ flat (tl0 (fwp Atop))) (objR os)). right. split; [reflexivity | cbn; nlia].
  - rewrite !length_app, len_flatR, cells_tl0_fwp by exact HA. unfold wB. cbn [Lc tc length]. nlia.
Qed.
Lemma flat_XA_len : length (flat XA) = 223.  Proof. vm_compute. reflexivity. Qed.
Lemma rl_B : (rl RR0A + rl RRtr = rl RR0B + N.to_nat 484302324 + 48)%nat.
Proof.
  unfold rl. pose proof lin3d20_drift.rlen_B as H.
  assert (E : lin3d20_drift.rlenN (RR0A ++ RRtr) = (lin3d20_drift.rlenN RR0A + lin3d20_drift.rlenN RRtr)%N).
  { vm_compute. reflexivity. }
  rewrite E in H. nlia.
Qed.
Lemma Frame_shift c w (z : list Sym) r : Frame c w (z *> r) -> Frame c (w + length z) r.
Proof.
  intros (q & W & h & R & E & H1 & H2 & H3). exists q, W, h, (R ++ z). rewrite Str_app_assoc.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. rewrite length_app. nlia.
Qed.
Theorem Frame_Aarr10 r : Frame (Aarr ([0]^^10 *> r)) (wA + 10) r.
Proof. change 10 with (length ([0]^^10 : list Sym)) at 2. apply Frame_shift, Frame_Aarr. Qed.
Theorem A_half_width Atop : (Z.of_nat (wA + 10) - Z.of_nat wX + Z.of_nat (wW Atop) - Z.of_nat (wB Atop) = -48)%Z.
Proof.
  unfold wA, wX, wW, wB. rewrite Lc_app, flat_XA_len. pose proof rl_B.
  assert (EA : Z.of_nat (N.to_nat nA) = 484302200%Z) by (rewrite N_nat_Z; reflexivity). nlia.
Qed.
Theorem leftend_A_half :
  (forall r, Aarr ([0]^^10 *> r) -[tm]->+ XAcfg r) /\
  (forall Atop os, Forall (le 2) Atop -> WS (Atop ++ KA) os -[tm]->+ Barr Atop os) /\
  (forall r, Frame (Aarr ([0]^^10 *> r)) (wA + 10) r) /\ (forall r, Frame (XAcfg r) wX r) /\
  (forall Atop os, Frame (WS (Atop ++ KA) os) (wW Atop) (objR os)) /\
  (forall Atop os, Forall (le 2) Atop -> Frame (Barr Atop os) (wB Atop) (objR os)) /\
  (forall Atop, (Z.of_nat (wA + 10) - Z.of_nat wX + Z.of_nat (wW Atop) - Z.of_nat (wB Atop) = -48)%Z).
Proof.
  split; [intro r; exact (cycA_full r)|].
  split; [intros Atop os HA; exact (arrive_KA Atop os HA)|].
  split; [exact Frame_Aarr10|]. split; [exact Frame_XA|]. split; [exact Frame_WS_KA|].
  split; [exact Frame_Barr|]. exact A_half_width.
Qed.
