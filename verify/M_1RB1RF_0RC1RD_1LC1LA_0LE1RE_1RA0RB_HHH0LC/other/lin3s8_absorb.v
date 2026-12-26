From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3s5_absorb lin3s5_child.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c3_marker lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition e0 (W : list rt) : Prop := W = [] \/ exists W0, W = W0 ++ [T0].
Lemma e0_tl x W : e0 (x :: W) -> e0 W.
Proof.
  intros [H|[W0 H]]; [discriminate|]. destruct W0 as [|y W0]; cbn in H; injection H as -> ->; [left; reflexivity|].
  right. exists W0. reflexivity.
Qed.
Lemma e0_not_Tp : ~ e0 [Tp].
Proof. intros [H|[W0 H]]; [discriminate|]. destruct W0 as [|y [|z W0]]; cbn in H; discriminate. Qed.
Definition sres_app (r : sres) (Z : list rt) : sres :=
  match r with End K => sweepE K Z | Turn K W' => Turn K (W' ++ Z) | Fail => Fail end.
Lemma sweepE_split_aux n : forall W, (length W <= n)%nat -> e0 W -> forall L Z,
  sweepE L (W ++ Z) = sres_app (sweepE L W) Z.
Proof.
  induction n as [|n IH]; intros W Hlen He L Z.
  - destruct W; [reflexivity | cbn in Hlen; lia].
  - destruct W as [|x W]; [reflexivity|].
    assert (HeW := e0_tl _ _ He). cbn [length] in Hlen.
    destruct x.
    + destruct W as [|y W]; [exfalso; exact (e0_not_Tp He)|].
      assert (HeW2 := e0_tl _ _ HeW). cbn [length] in Hlen.
      destruct y; cbn [sweepE app].
      *
        destruct L as [|t L]; [reflexivity|]. destruct (3 <=? t)%nat.
        -- cbn [sres_app]. rewrite <- !app_assoc. reflexivity.
        -- destruct (t =? 2)%nat; [|reflexivity]. destruct L as [|s L]; [reflexivity|]. apply IH; [lia | exact HeW2].
      *  apply IH; [lia | exact HeW2].
      *
        destruct L as [|t L]; [reflexivity|]. destruct (3 <=? t)%nat.
        -- cbn [sres_app]. rewrite <- !app_assoc. reflexivity.
        -- destruct (t =? 2)%nat; [|reflexivity]. destruct L as [|s L]; [reflexivity|]. apply IH; [lia | exact HeW2].
    + cbn [sweepE app]. apply IH; [lia | exact HeW].
    + cbn [sweepE app]. apply IH; [lia | exact HeW].
Qed.
Lemma sweepE_split W L Z : e0 W -> sweepE L (W ++ Z) = sres_app (sweepE L W) Z.
Proof. intro He. exact (sweepE_split_aux (length W) W (le_n _) He L Z). Qed.
Lemma roundT_End W T Y T' c : roundT (Tp :: T1 :: W) T = Some (Y, T', c) -> c <> 0%nat ->
  exists K, sweepE [3] W = End K.
Proof.
  cbn [roundT]. destruct (sweepE [3] W) as [K W'|K|]; [| eauto | discriminate].
  destruct (walk K W'); [|discriminate]. intros E Hc. injection E as _ _ <-. lia.
Qed.
Lemma contact_end W Y c : e0 W -> roundT (Tp :: T1 :: W ++ [Tp; T1; T0]) t1 = Some (Y, t1, c) -> c <> 0%nat ->
  mcontact (Tp :: T1 :: W) t1 2 = Some (Y, t1, c).
Proof.
  intros He HR Hc.
  destruct (roundT_End _ _ _ _ _ HR Hc) as [K' HK'].
  rewrite sweepE_split in HK' by exact He.
  destruct (sweepE [3] W) as [K W'|K|] eqn:Es; cbn [sres_app] in HK'; try discriminate.
  rewrite (mcontact_t1_g2 W K Es). exact HR.
Qed.
Definition decy (x : ps) : ps := match x with pD => pDp | pC => pD | pB => pBp | pA => pB | y => y end.
Lemma valW_suffix u v : (valW v <= valW (u ++ v))%N.
Proof. induction u as [|x u IH]; cbn [app valW]; lia. Qed.
Lemma blk_dec1 u : forall y, nfz y = true -> okW (u ++ [y; pDp]) ->
  blkN (length u + 2) (valW (u ++ [y; pDp]) - 1) = u ++ [decy y; pB].
Proof.
  induction u as [|x u IH]; intros y Hy Hok.
  - destruct y; cbn in Hy; try discriminate; vm_compute; reflexivity.
  - cbn [app okW] in Hok. destruct Hok as [Hok Hx].
    specialize (IH y Hy Hok).
    destruct (okW_blk _ Hok) as [Hlt _].
    set (v := valW (u ++ [y; pDp])) in *.
    set (n := (length u + 2)%nat) in *.
    assert (Elen : length (u ++ [y; pDp]) = n) by (unfold n; rewrite length_app; cbn; lia).
    rewrite Elen in Hlt, Hx.
    assert (Hv1 : (1 <= v)%N).
    { unfold v. pose proof (valW_suffix u [y; pDp]) as E. cbn [valW length offp] in E.
      destruct y; cbn in Hy; try discriminate; cbn [offp] in E; pose proof (LpN_pos 1); lia. }
    change (blkN (S n) (offp x (LpN (length (u ++ [y; pDp]))) + v - 1) = x :: u ++ [decy y; pB]).
    rewrite Elen. cbn [blkN].
    set (l := LpN n) in *.
    destruct x; cbn [offp] in *; ncases; try (f_equal; rewrite <- IH; f_equal; lia);
      exfalso; destruct u; discriminate.
Qed.
Lemma decy_cellsW u y : nfz y = true -> cellsW (u ++ [decy y; pB]) = (cellsW (u ++ [y; pDp]) + 1)%N.
Proof. intro Hy. rewrite !cellsW_app. destruct y; cbn in Hy |- *; try discriminate; lia. Qed.
Lemma dec_cells w : NF w -> w <> [] -> okW (w ++ [pDp]) ->
  blkN (S (length w)) (valW (w ++ [pDp]) - 1) <> [] /\
  cellsW (blkN (S (length w)) (valW (w ++ [pDp]) - 1)) = (cellsW (w ++ [pDp]) + 1)%N /\
  (1 <= valW (w ++ [pDp]))%N.
Proof.
  intros Hn Hne Hok. destruct (exists_last Hne) as (u & y & ->).
  apply NF_app in Hn as [_ Hy]. inversion Hy as [|? ? Hy' _]; subst.
  rewrite <- app_assoc in *. cbn [app] in *.
  rewrite length_app. cbn [length]. replace (S (length u + 1)) with (length u + 2)%nat by lia.
  rewrite (blk_dec1 u y Hy' Hok). split; [destruct u; discriminate|]. split; [apply decy_cellsW; exact Hy'|].
  pose proof (valW_suffix u [y; pDp]) as E. cbn [valW length offp] in E.
  destruct y; cbn in Hy'; try discriminate; cbn [offp] in E; pose proof (LpN_pos 1); lia.
Qed.
Definition famPT (F : fam) : option nat :=
  match F with FO P t1 | FE P t1 => Some P | _ => None end.
Definition famS (F : fam) : fam :=
  match F with FO P T => FO (S P) T | FE P T => FE (S P) T | FVE P => FVE (S P) | FVO P => FVO (S P) end.
Definition vOf (F : fam) (xm : bool) (LP rho : N) : N :=
  match F with FO _ _ => sOf xm LP rho | _ => rho end.
Definition preD (F : fam) (xm : bool) : list nat := match F with FO _ _ => [2; xd xm]%nat | _ => [2%nat] end.
Lemma famPT_spec F P : famPT F = Some P -> F = FO P t1 \/ F = FE P t1.
Proof. destruct F as [P0 []|P0 []|P0|P0]; cbn; try discriminate; intro H; injection H as <-; auto. Qed.
Lemma phiA_digits F P xm rho : famPT F = Some P -> (rho < LpN P)%N ->
  phiFN F (vOf F xm (LpN P) rho) = (preD F xm ++ dg (blkN P rho) ++ [0%nat], t1).
Proof.
  intros HF Hr. destruct (famPT_spec _ _ HF) as [-> | ->]; cbn [phiFN vOf preD].
  - rewrite phiON_sOf by exact Hr. reflexivity.
  - unfold phiEN. rewrite blkFast_eq. reflexivity.
Qed.
Lemma famPT_S F P : famPT F = Some P -> famPT (famS F) = Some (S P).
Proof. intro HF. destruct (famPT_spec _ _ HF) as [-> | ->]; reflexivity. Qed.
Lemma preD_S F xm : preD (famS F) xm = preD F xm.
Proof. destruct F; reflexivity. Qed.
Lemma cellsD_dg' w : N.of_nat (lin3s5_child.cellsD (dg w)) = (6 * N.of_nat (length w) + cellsW w)%N.
Proof. exact (cellsD_dg w). Qed.
Lemma rl_enc_cellsD D : rl (enc D) = lin3s5_child.cellsD D.
Proof. rewrite lin3s5_child.cellsD_eq. unfold cellsP. cbn [tlen tc length fst snd]. lia. Qed.
Definition baseA (F : fam) (xm : bool) (P : nat) : N :=
  (N.of_nat (lin3s5_child.cellsD (preD F xm)) + 6 * N.of_nat P + 3 + 1)%N.
Lemma cellsA F P xm rho : famPT F = Some P -> (rho < LpN P)%N ->
  N.of_nat (cellsFN F (vOf F xm (LpN P) rho)) = (baseA F xm P + cellsW (blkN P rho))%N.
Proof.
  intros HF Hr. unfold cellsFN. rewrite phiA_digits by assumption. cbn [fst snd].
  rewrite rl_enc_cellsD, !lin3s7_cells.cellsD_app, !Nat2N.inj_add, cellsD_dg', blkN_length.
  unfold baseA. cbn [lin3s5_child.cellsD tlen tc length]. lia.
Qed.
Lemma famPT_ok F P : famPT F = Some P -> famOK F.
Proof. intro HF. destruct (famPT_spec _ _ HF) as [-> | ->]; cbn; auto. Qed.
Lemma vOf_sub F P xm L rho d : famPT F = Some P -> (d <= rho)%N -> vOf F xm L (rho - d) = (vOf F xm L rho - d)%N.
Proof. intros HF Hd. destruct (famPT_spec _ _ HF) as [-> | ->]; cbn [vOf]; [unfold sOf; destruct xm|]; lia. Qed.
Lemma vOf_ge F P xm L rho : famPT F = Some P -> (rho <= vOf F xm L rho)%N.
Proof. intros HF. destruct (famPT_spec _ _ HF) as [-> | ->]; cbn [vOf]; [unfold sOf; destruct xm|]; lia. Qed.
Lemma vOf_max F P xm rho : famPT F = Some P -> (rho < LpN P)%N -> (vOf F xm (LpN P) rho <= maxSN F)%N.
Proof. intros HF Hr. destruct (famPT_spec _ _ HF) as [-> | ->]; cbn [vOf maxSN]; [unfold sOf; destruct xm|]; lia. Qed.
Lemma roundT_phiN F s : famOK F -> (1 <= s)%N -> (s <= maxSN F)%N -> exists c,
  roundT (enc (fst (phiFN F s))) (snd (phiFN F s)) = Some (enc (fst (phiFN F (s - 1))), snd (phiFN F (s - 1)), c).
Proof.
  intros HF H1 H2. rewrite <- (N2Nat.id s) in *. rewrite maxSN_eq in H2.
  destruct (phiF_step F HF (N.to_nat s) ltac:(lia)) as [c Hc]. exists c. unfold encF in Hc.
  replace (N.of_nat (N.to_nat s) - 1)%N with (N.of_nat (N.to_nat s - 1)) by lia. rewrite !phiFN_eq. exact Hc.
Qed.
Lemma enc_pre F xm w : exists Wt, enc (preD F xm ++ dg w ++ [0%nat]) = Tp :: T1 :: Wt /\ e0 Wt.
Proof.
  assert (E0 : forall A, exists W0, A ++ enc (dg w ++ [0%nat]) = W0 ++ [T0]).
  { intro A. rewrite enc_app. cbn [enc dt app]. exists (A ++ enc (dg w)). rewrite <- app_assoc. reflexivity. }
  destruct F; cbn [preD app enc dt repeat].
  all: try (exists (enc (dg w ++ [0%nat])); split; [reflexivity|]; right; exact (E0 [])).
  all: exists (dt (xd xm) ++ enc (dg w ++ [0%nat])); split; [reflexivity|]; right; exact (E0 _).
Qed.
Definition AInv (F : fam) (s : N) (a : fstate) : Prop :=
  let '(LP, xm, rho, Dv, b) := a in
  exists P, famPT F = Some P /\ (2 <= P)%nat /\ LP = LpN P /\ (s + 1 = vOf F xm LP rho)%N /\ b = pDp /\
    InvB P rho Dv pDp.
Definition isDp (b : ps) : bool := match b with pDp => true | _ => false end.
Definition absF (F : fam) (a : fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  let '(LP, xm, rho, Dv, b) := a in
  match famPT F with
  | Some P =>
    match R with
    | (S0, G) :: (S1, m) :: (S0, H) :: R' =>
      if ((m =? 6)%N && (4 <=? H)%N && (2 <=? P)%nat && isDp b)%bool then
        match fastStep8 P rho Dv pDp (G + 4) with
        | Some (k1, rho2, D2) =>
          let LP2 := (4 * LP + 1)%N in
          Some ((3 * k1)%N, famS F, (vOf (famS F) xm LP2 rho2 - 1)%N, (LP2, xm, rho2, D2, pDp), pushn S0 (H - 4) R')
        | None => None
        end
      else None
    | _ => None
    end
  | None => None
  end.
Lemma InvB_blk P rho D : InvB P rho D pDp -> exists w, blkN P rho = w ++ [pDp] /\ okW (w ++ [pDp]) /\ NF w /\
  S (length w) = P /\ valW (w ++ [pDp]) = rho /\ (rho < LpN P)%N.
Proof.
  intros (w & Hok & Hn & Hl & Hv & _ & _). exists w.
  destruct (okW_blk _ Hok) as [Hlt Hb]. rewrite length_app in Hlt, Hb. cbn [length] in Hlt, Hb.
  rewrite Nat.add_1_r, Hl, Hv in Hlt, Hb. auto 6.
Qed.
Theorem absF_sound F s a R inc F2 s2 a2 R2 l0 n : (s <= maxSN F)%N -> AInv F s a ->
  absF F a R = Some (inc, F2, s2, a2, R2) ->
  famOK F2 /\ (s2 <= maxSN F2)%N /\ AInv F2 s2 a2 /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat inc + n) (enc (fst (phiFN F2 s2))) (tc (snd (phiFN F2 s2)) *> den R2 0inf).
Proof.
  destruct a as [[[[LP xm] rho] D] b]. intros Hs (P & HP & HP2 & -> & Hv & -> & HI). unfold absF. rewrite HP.
  pose proof (famPT_ok _ _ HP) as HF.
  destruct R as [|[[] G] [|[[] m] [|[[] H] R']]]; try discriminate.
  destruct ((m =? 6)%N && (4 <=? H)%N && (2 <=? P)%nat && isDp pDp)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb _]. apply andb_prop in Eb as [Eb _]. apply andb_prop in Eb as [Em HH].
  apply N.eqb_eq in Em. subst m. apply N.leb_le in HH.
  destruct (fastStep8 P rho D pDp (G + 4)) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
  intro E. injection E as Ei EF2 Es2 Ea2 ER2.
  assert (Ei' : inc = (3 * k1)%N) by (rewrite <- Ei; reflexivity).
  assert (Es2' : s2 = (vOf (famS F) xm (LpN (S P)) rho2 - 1)%N) by (rewrite <- Es2; reflexivity).
  assert (Ea2' : a2 = (LpN (S P), xm, rho2, D2, pDp)) by (rewrite <- Ea2; reflexivity).
  clear Ei Es2 Ea2. subst inc s2 a2 F2 R2.
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Ef) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  destruct (InvB_blk _ _ _ HI) as (w & Ebw & Hokw & Hnw & Hlw & Hvw & Hlt).
  assert (HbW : blkN P rho = W) by (destruct (okW_blk W Hok) as [_ E]; rewrite HlW, HvW in E; exact E).
  assert (Hwne : w <> []) by (intro E; subst w; cbn in Hlw; lia).
  destruct (dec_cells w Hnw Hwne Hokw) as (_ & Hdc & Hr1). rewrite Hlw, Hvw in Hdc. rewrite Hvw in Hr1.
  set (k := (k1 - 1)%N).
  assert (Es : s = vOf F xm (LpN P) (rho - 1)) by (rewrite (vOf_sub F P) by (exact HP || lia); lia).
  assert (HltW' : (rho - k1 < LpN P)%N) by lia.
  assert (Esk : (s - k = vOf F xm (LpN P) (rho - k1))%N).
  { rewrite Es, !(vOf_sub F P) by (exact HP || lia). unfold k. lia. }
  assert (HbW' : blkN P (rho - k1) = W').
  { destruct (okW_blk W' Hok') as [_ E]. rewrite HlW' in E. replace (rho - k1)%N with (valW W') by lia. exact E. }
  pose proof (cellsA F P xm (rho - 1) HP ltac:(lia)) as C1. rewrite <- Es, Hdc, <- Ebw, HbW in C1.
  pose proof (cellsA F P xm (rho - k1) HP HltW') as C2. rewrite <- Esk, HbW' in C2.
  pose proof (vOf_ge F P xm (LpN P) (rho - 1) HP) as Hge.
  assert (Hks : (k <= s)%N) by (unfold k; lia).
  assert (Hu : usedFN F s k = (G - 2)%N) by (unfold usedFN; rewrite C1, C2; unfold k; lia).
  assert (Hub : (usedFN F s k <= G)%N) by lia.
  destruct (phi_jump_N F s k G l0 n (mk6 *> [S0]^^(N.to_nat H) *> den R' 0inf) HF Hs Hks Hub) as (t1' & _ & Rj).
  assert (EG2 : (G - usedFN F s k = 2)%N) by lia.
  rewrite EG2 in Rj.
  set (F2 := famS F).
  assert (HP2' : famPT F2 = Some (S P)) by exact (famPT_S F P HP).
  assert (HF2 : famOK F2) by exact (famPT_ok _ _ HP2').
  destruct (okW_blk _ Hok2) as [Hlt2 Hb2]. rewrite length_app, HlW', Ev2 in Hlt2, Hb2. cbn [length] in Hlt2, Hb2.
  rewrite Nat.add_1_r in Hlt2, Hb2.
  assert (HW'ne : W' <> []) by (intro E; rewrite E in HlW'; cbn in HlW'; lia).
  destruct (dec_cells W' HnW' HW'ne Hok2) as (_ & Hdc2 & Hr2). rewrite HlW', Ev2 in Hdc2. rewrite Ev2 in Hr2.
  set (V2 := vOf F2 xm (LpN (S P)) rho2).
  assert (EV2 : (V2 - 1 = vOf F2 xm (LpN (S P)) (rho2 - 1))%N) by (unfold V2; rewrite (vOf_sub F2 (S P)) by (exact HP2' || lia); reflexivity).
  pose proof (vOf_ge F2 (S P) xm (LpN (S P)) rho2 HP2') as Hge2. fold V2 in Hge2.
  pose proof (vOf_max F2 (S P) xm rho2 HP2' Hlt2) as Hmx2. fold V2 in Hmx2.
  destruct (roundT_phiN F2 V2 HF2 ltac:(lia) Hmx2) as [c Hc2].
  assert (Hcell : (N.of_nat (cellsFN F2 V2) + N.of_nat c = N.of_nat (cellsFN F2 (V2 - 1)) + 3)%N).
  { pose proof (roundT_cells _ _ _ _ _ Hc2) as E. unfold cellsFN. lia. }
  pose proof (cellsA F2 (S P) xm rho2 HP2' Hlt2) as C3. fold V2 in C3. rewrite Hb2 in C3.
  pose proof (cellsA F2 (S P) xm (rho2 - 1) HP2' ltac:(lia)) as C4. rewrite <- EV2, Hdc2 in C4.
  assert (Ec4 : c = 4%nat) by lia. subst c.
  pose proof (phiA_digits F P xm (rho - k1) HP HltW') as Ed1. rewrite <- Esk, HbW' in Ed1.
  pose proof (phiA_digits F2 (S P) xm rho2 HP2' Hlt2) as Ed2. fold V2 in Ed2. rewrite Hb2 in Ed2.
  assert (Esn : enc (fst (phiFN F (s - k))) ++ [Tp; T1; T0] = enc (fst (phiFN F2 V2))).
  { rewrite Ed1, Ed2. cbn [fst]. unfold F2. rewrite preD_S, dg_app.
    change [Tp; T1; T0] with (enc [2%nat; 0%nat]). rewrite <- enc_app. f_equal.
    cbn [pdig dg app]. rewrite <- !app_assoc. reflexivity. }
  assert (Et1 : snd (phiFN F2 V2) = t1) by (rewrite Ed2; reflexivity).
  assert (Et1' : snd (phiFN F2 (V2 - 1)) = t1)
    by (rewrite EV2, (phiA_digits F2 (S P) xm (rho2 - 1) HP2' ltac:(lia)); reflexivity).
  rewrite <- Esn, Et1, Et1' in Hc2.
  destruct (enc_pre F xm W') as (Wt & EWt & He0).
  assert (EX : enc (fst (phiFN F (s - k))) = Tp :: T1 :: Wt) by (rewrite Ed1; exact EWt).
  rewrite EX in Hc2. cbn [app] in Hc2.
  pose proof (contact_end Wt _ 4 He0 Hc2 ltac:(lia)) as HM. rewrite <- EX in HM.
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * N.to_nat k + n) ([S0]^^(N.to_nat (H - 4)) *> den R' 0inf) HM) as Rc.
  apply progress_evstep in Rc.
  split; [exact HF2|]. split; [rewrite EV2; apply (vOf_max F2 (S P)); [exact HP2' | lia]|].
  split.
  { exists (S P). split; [exact HP2'|]. split; [lia|]. split; [reflexivity|]. split; [fold V2; lia|].
    split; [reflexivity|]. exists W'. refine (conj Hok2 (conj HnW' (conj _ (conj Ev2 (conj _ (or_introl eq_refl))))));
      [lia | rewrite sD_app; cbn [sD dlt]; lia]. }
  cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6.
  assert (Ets : snd (phiFN F s) = t1) by (rewrite Es, (phiA_digits F P xm (rho - 1) HP ltac:(lia)); reflexivity).
  assert (Etk : snd (phiFN F (s - k)) = t1) by (rewrite Ed1; reflexivity).
  rewrite Etk, Ets in Rj. rewrite Ets.
  eapply evstep_trans; [apply (without_counter _ _ _ _ Rj)|].
  replace (N.to_nat H) with (4 + N.to_nat (H - 4))%nat by lia. rewrite <- app_lpow_add.
  change (N.to_nat 2) with 2%nat.
  eapply evstep_trans; [exact Rc|].
  rewrite pushn_den, Et1'.
  replace (3 + (3 * N.to_nat k + n))%nat with (N.to_nat (3 * k1) + n)%nat by (unfold k; lia).
  apply evstep_refl.
Qed.
Definition AInvO (F : fam) (s : N) (a : option fstate) : Prop := match a with Some a0 => AInv F s a0 | None => True end.
Definition anaA (F : fam) (s : N) : option fstate :=
  match famPT F with
  | Some P =>
    let LP := lin3e0_fastphi.LpF P in
    let V := (s + 1)%N in
    let xr := match F with
              | FO _ _ => if (V <=? LP)%N then (true, (V - 1)%N) else (false, (V - LP - 1)%N)
              | _ => (true, V)
              end in
    let xm := fst xr in let rho := snd xr in
    if ((rho <? LP)%N && (vOf F xm LP rho =? V)%N && Nat.leb 2 P)%bool then
      let W := lin3e1b_fastphi2.blkW2 P rho in
      if (nfb (removelast W) && isDp (last W pA))%bool then Some (LP, xm, rho, sD W, pDp) else None
    else None
  | None => None
  end.
Lemma anaA_ok F s : AInvO F s (anaA F s).
Proof.
  unfold anaA. destruct (famPT F) as [P|] eqn:HP; [|exact I].
  rewrite lin3e0_fastphi.LpF_eq.
  set (xr := match F with
             | FO _ _ => if (s + 1 <=? LpN P)%N then (true, (s + 1 - 1)%N) else (false, (s + 1 - LpN P - 1)%N)
             | _ => (true, (s + 1)%N)
             end).
  set (xm := fst xr). set (rho := snd xr).
  destruct ((rho <? LpN P)%N && (vOf F xm (LpN P) rho =? s + 1)%N && Nat.leb 2 P)%bool eqn:E1; [|exact I].
  apply andb_prop in E1 as [E1 HP2]. apply andb_prop in E1 as [Hr EV].
  apply N.ltb_lt in Hr. apply N.eqb_eq in EV. apply Nat.leb_le in HP2.
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq.
  destruct (nfb (removelast (blkN P rho)) && isDp (last (blkN P rho) pA))%bool eqn:E; [|exact I].
  apply andb_prop in E as [Hn Hb].
  set (W := blkN P rho) in *.
  assert (HW : W <> []) by (intro E; pose proof (blkN_length P rho) as HL; fold W in HL; rewrite E in HL; cbn in HL; lia).
  pose proof (app_removelast_last pA HW) as EW.
  assert (Hlast : last W pA = pDp) by (destruct (last W pA); cbn in Hb; try discriminate; reflexivity).
  rewrite Hlast in EW.
  assert (Hf : fzl W = true) by (rewrite EW; apply fzl_nfb; exact Hn).
  destruct (blk_okW P rho Hr Hf) as [Hok Hv]. fold W in Hok, Hv.
  exists P. split; [exact HP|]. split; [exact HP2|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|].
  exists (removelast W). rewrite <- EW. repeat split; try assumption.
  - exact (nfb_NF _ Hn).
  - pose proof (blkN_length P rho) as HL. fold W in HL. rewrite EW, length_app in HL. cbn in HL. lia.
  - left; reflexivity.
Qed.
Definition absO (F : fam) (a : option fstate) (R : list run) : option (N * fam * N * fstate * list run) :=
  match a with Some a0 => absF F a0 R | None => None end.
Fixpoint absorbLoop8 (fu fuel : nat) (F : fam) (s : N) (a : option fstate) (n : N) (R : list run) (st : nat)
  : fam * N * N * list run * nat :=
  match fuel with
  | O => (F, s, n, R, st)
  | S f =>
    match absO F a R with
    | Some (inc, F2, s2, a2, R2) => absorbLoop8 fu f F2 s2 (Some a2) (n + inc)%N R2 (S st)
    | None =>
      match lin3s5_absorb.absorbStep3 fu F s (lin3e1b_fastphi2.phiFNW2 F s) ((-2)%Z, 0%Z) R with
      | Some (inc, F2, s2, _, _, R2) => absorbLoop8 fu f F2 s2 (anaA F2 s2) (n + inc)%N R2 (S st)
      | None => (F, s, n, R, st)
      end
    end
  end.
Theorem absorbLoop8_sound fu fuel : forall F s a n R st F' s' n' R' st' l0, famOK F -> (s <= maxSN F)%N ->
  AInvO F s a -> absorbLoop8 fu fuel F s a n R st = (F', s', n', R', st') ->
  cfgR l0 (N.to_nat n) (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den R 0inf) -[tm]->*
  cfgR l0 (N.to_nat n') (enc (fst (phiFN F' s'))) (tc (snd (phiFN F' s')) *> den R' 0inf).
Proof.
  induction fuel as [|f IH]; intros F s a n R st F' s' n' R' st' l0 HF Hs Ha H; cbn [absorbLoop8] in H.
  - injection H as <- <- <- <- <-. apply evstep_refl.
  - destruct (absO F a R) as [[[[[inc F2] s2] a2] R2]|] eqn:EA.
    + destruct a as [a0|]; [|discriminate]. cbn [absO] in EA.
      destruct (absF_sound F s a0 R inc F2 s2 a2 R2 l0 (N.to_nat n) Hs Ha EA) as (HF2 & Hs2 & Ha2 & R1).
      eapply evstep_trans; [exact R1|].
      replace (N.to_nat inc + N.to_nat n)%nat with (N.to_nat (n + inc)) by lia.
      exact (IH _ _ (Some a2) _ _ _ _ _ _ _ _ l0 HF2 Hs2 Ha2 H).
    + destruct (lin3s5_absorb.absorbStep3 fu F s (lin3e1b_fastphi2.phiFNW2 F s) ((-2)%Z, 0%Z) R)
        as [[[[[[inc F2] s2] PS2] dh2] R2]|] eqn:E.
      * destruct (lin3s5_absorb.absorbStep3_sound fu F s _ _ R inc F2 s2 PS2 dh2 R2 l0 (N.to_nat n) HF Hs eq_refl E)
          as (HF2 & Hs2 & _ & R1).
        eapply evstep_trans; [exact R1|].
        replace (N.to_nat inc + N.to_nat n)%nat with (N.to_nat (n + inc)) by lia.
        exact (IH _ _ _ _ _ _ _ _ _ _ _ l0 HF2 Hs2 (anaA_ok F2 s2) H).
      * injection H as <- <- <- <- <-. apply evstep_refl.
Qed.
Definition try_absorb8F (fu fuel : nat) (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (Fm, sm) =>
          if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm))%bool then
          let PS := lin3e1b_fastphi2.phiFNW2 Fm sm in
          if (list_nat_eqb Dg (fst PS) && tail_eqb T (snd PS))%bool
          then
          match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
          | Some Rr =>
            let '(F', s', n', R', st) := absorbLoop8 fu fuel Fm sm (anaA Fm sm) n Rr 0 in
            match st with
            | O => None
            | _ => let PS' := lin3e1b_fastphi2.phiFNW2 F' s' in Some (lm_out L0 n' (enc (fst PS')) (snd PS') R', 0%N)
            end
          | None => None
          end
          else None
          else None
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_absorb8F_sound fu fuel c c' k : try_absorb8F fu fuel c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; cbn [try_absorb8F]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (decodeW Dg T) as [[Fm sm]|]; [|discriminate].
  destruct (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm))%bool eqn:Eb; [|discriminate].
  destruct (list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiFNW2 Fm sm)) && tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm sm)))%bool
    eqn:Eb'; [|discriminate].
  apply andb_prop in Eb as [HF Hs]. apply andb_prop in Eb' as [E3 E4].
  apply famOKb_sound in HF. apply N.leb_le in Hs. rewrite lin3e0_fastphi.maxSNW_eq in Hs.
  apply list_nat_eqb_eq in E3. apply tail_eqb_eq in E4.
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [Rr|] eqn:E5; [|discriminate].
  destruct (absorbLoop8 fu fuel Fm sm (anaA Fm sm) n Rr 0) as [[[[F' s'] n'] R'] st] eqn:EL.
  destruct st as [|st]; [discriminate|].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  pose proof (absorbLoop8_sound fu fuel Fm sm _ n Rr 0 F' s' n' R' (S st) (den L0 0inf) HF Hs (anaA_ok Fm sm) EL) as Hr.
  rewrite lin3e1b_fastphi2.phiFNW2_eq in E3, E4.
  rewrite <- E3, <- E4 in Hr.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ (lm_in LL RR n L0 (enc Dg) T _ E1 E5)).
  rewrite lm_out_den, lin3e1b_fastphi2.phiFNW2_eq.
  apply multistep_evstep_iff in Hr. destruct Hr as [t Ht].
  exists t. split; [lia|]. exact Ht.
Qed.
Definition try_absorb8 (c : rcfg) : option (rcfg * N) := try_absorb8F lin3s5_absorb.fuA lin3s5_absorb.fuL c.
Theorem try_absorb8_sound c c' k : try_absorb8 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. exact (try_absorb8F_sound lin3s5_absorb.fuA lin3s5_absorb.fuL c c' k). Qed.
