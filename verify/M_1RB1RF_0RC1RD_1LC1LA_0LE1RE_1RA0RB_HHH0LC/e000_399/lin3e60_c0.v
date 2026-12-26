From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3e0_fastphi lin3m1_shed lin3r6_desc lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d24_leftend lin3r20_round lin3s7_blk lin3e15_psi lin3e15_cross lin3e17_val lin3e22_aend lin3e22_fam lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e48_abse lin3e50_btrain lin3e51_blife lin3e51_wake lin3e51_wakef lin3e58_eb lin3e56_memo.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma tail_train q r : mk6 *> retS (dstk q) (rs [T0] ([S1] *> r)) = trainR (dts (S q)) (Db *> r).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [dstk]. rewrite retS_app. cbn [retS]. rewrite Nat.sub_diag. cbn [lpow Str_app app].
  change (dts (S (S q))) with (6 * Lp (S q) :: dts (S q)). cbn [trainR]. rewrite <- IH.
  replace (lin3r6_desc.gtok (S q) - 2) with (6 * Lp (S q)) by (unfold lin3r6_desc.gtok; lia).
  reflexivity.
Qed.
Lemma dts_dtsN q : map N.to_nat (dtsN q) = dts q.
Proof.
  induction q as [|q IH]; [reflexivity|]. cbn [dtsN dts map]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq. f_equal. lia.
Qed.
Lemma some_inj {A} (a b : A) : Some a = Some b -> a = b.
Proof. intro H. injection H. auto. Qed.
Local Open Scope N_scope.
Lemma aend0_out p k0 jw x G g l rr : win0 p k0 jw x = true -> x < 2 * p4 (S p) -> 6 <= G -> 4100 <= g ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z ->
  (1 <= p)%nat /\ AEndOut p true (wFresh (S p)) G 2 g l rr.
Proof.
  unfold win0. intros HW Hxlt HG Hg ET.
  apply andb_prop in HW as [HW H8]. apply andb_prop in HW as [HW H7]. apply andb_prop in HW as [HW H6].
  apply andb_prop in HW as [HW H5]. apply andb_prop in HW as [HW H4]. apply andb_prop in HW as [HW H3].
  apply andb_prop in HW as [H1' H2].
  apply Nat.leb_le in H1'. apply Nat.leb_le in H2. apply Nat.leb_le in H3. apply N.leb_le in H4. apply N.eqb_eq in H5.
  apply negb_true_iff in H6. apply N.eqb_neq in H6. apply okb_ok in H7.
  destruct (rev (lowW x jw)) as [|[] [|[] rw1]] eqn:ER; try discriminate.
  destruct (lin3e15_cross.okGS (rev rw1 ++ [pA; pDp])) as [[l0 sl0]|] eqn:EK; [|discriminate].
  apply N.leb_le in H8.
  assert (EW : lowW x jw = rev rw1 ++ [pB; pA]).
  { rewrite <- (rev_involutive (lowW x jw)), ER. cbn [rev]. rewrite <- app_assoc. reflexivity. }
  destruct (fresh_reg (S p) ltac:(lia)) as (ERg & Hw & Lw & H1).
  split; [lia|].
  exact (e22_aend0 p k0 jw x H1' H2 H3 H4 H5 Hxlt H6 true _ G 2 g l rr (rev rw1) l0 sl0 H7 EW EK H8 Hw Lw H1 HG Hg ET).
Qed.
Local Close Scope N_scope.
Theorem cycle0_gen p KAc KBc gA0 gB0 NA NB0 n0 G Fb R X : 1 <= p -> Forall (le 2) KAc -> Forall (le 2) KBc -> Fin X ->
  MemoAf p KAc KBc gA0 NA -> MemoB0f p KAc KBc gA0 gB0 NB0 ->
  Start p KAc G Fb R -[tm]->+ lin3w_wipe.CHr 0inf (KAc ++ KA) (repeat Tp (S n0)) X ->
  NB0 <= n0 -> NA <= gd p ->
  (Kd p <= Z.of_nat (n0 - (S (mA p gA0 gB0 0) - gB0)) - Uout p)%Z ->
  Start p KAc G Fb R -[tm]->+
  SA p KAc gA0 gB0 0 (Z.to_N (Z.of_nat (n0 - (S (mA p gA0 gB0 0) - gB0)) - Uout p - Kd p)) X.
Proof.
  intros Hp HKA HKB HX MA MB W1 HNB HNA HKd.
  set (dB := S (mA p gA0 gB0 0) - gB0) in *.
  set (y := (Z.of_nat (n0 - dB) - Uout p)%Z) in *.
  pose proof (ret_run KAc (repeat Tp (S n0)) X HKA eq_refl) as W2. rewrite rs_tl0_rep in W2.
  pose proof (MB n0 X HX HNB) as W3. fold dB in W3.
  pose proof (lin3m1_shed.train_free_x p y (n0 - dB) 0inf [] (KBc ++ KA) 2 X Hp (Forall_nil _)
                ltac:(unfold y; lia) HKd) as W4.
  cbn [app] in W4.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W4. cbn [hd tl lin3w_episodes.fw fold_left] in W4.
  rewrite (rs_tl0_rep 6) in W4. change lin3d27_death.Ddeath with Dd in W4. rewrite death_tail in W4.
  change (6 * Lp p) with (gd p) in W4.
  set (Y := trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (y - Kd p)) *> X)) in *.
  assert (HY : Fin Y) by (apply Fin_trainR, Fin_app, Fin_pow, HX).
  pose proof (ret_run KBc (repeat Tp (S (gd p - 1))) ([S0] *> Y) HKB eq_refl) as W5. rewrite rs_tl0_rep in W5.
  assert (Egd : 1 <= gd p) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  assert (E0 : [S0]^^(gd p - 1) *> [S0] *> Y = [S0]^^(gd p) *> Y).
  { replace (gd p) with (S (gd p - 1)) at 2 by lia.
    change ([S0] *> Y) with (S0 >> Y). rewrite lin3w_episodes.zeros_snoc'. reflexivity. }
  rewrite E0 in W5.
  pose proof (MA (gd p) Y HY HNA) as W6.
  eapply progress_trans; [exact W1|].
  eapply progress_evstep_trans; [exact W2|].
  eapply evstep_trans; [exact W3|].
  apply progress_evstep.
  eapply progress_trans; [exact W4|].
  eapply progress_evstep_trans; [exact W5|].
  unfold lin3e23_body.SA. cbn [seq map app trainR].
  replace (N.to_nat (Z.to_N (y - Kd p))) with (Z.to_nat (y - Kd p)) by lia.
  exact W6.
Qed.
Local Open Scope Z_scope.
Definition c0V (p : nat) (x G Fb : N) (hs : list N) (g : N) : nat * N * N :=
  let PF := (2 * p + 4 + length hs + 2)%nat in
  let A := absI (EvEOf p x - Z.of_N (Fb - 4)) hs in
  (Nat.pred PF,
   Z.to_N (16 * A + 16 + 2 * Z.of_nat (length hs + 2) + (aOf p x G - EvEOf p x) + Z.of_N (Fb - 4) + Z.of_N (sumN hs)),
   Z.to_N (Z.of_N g - (16 * A + 16) + Z.of_N (baseF (FE PF t1)) - 2 * Z.of_nat PF
               - Z.of_nat (cellsFN (FE PF t1) 0) - Z.of_N (cOvN PF))).
Definition cyc0V (l : Lv) (x G Fb : N) (hs : list N) (g : N) : nat * N * N :=
  let '(Pb, n0, g') := c0V (lp l) x G Fb hs g in
  (Pb, Z.to_N (Z.of_N n0 - 1 - (Z.of_N (lgSB l) - lgB l) - cUB (lc l) - cKd (lc l)), g').
Lemma Fin_fzB Pb v : Fin v -> Fin (fzB Pb v).
Proof. intro H. unfold fzB. apply (Fin_app (repeat S1 7)). rewrite rs_flat. apply Fin_app. exact H. Qed.
