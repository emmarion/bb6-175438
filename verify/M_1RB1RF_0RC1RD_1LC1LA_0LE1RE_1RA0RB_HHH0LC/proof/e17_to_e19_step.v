(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c6_to_m1_ucert d31_to_e16_pi d40_to_r20_jumpc
 r13_to_r13_tlaw.
From L3 Require lin3e15_psi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s8_absorb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3c3_marker lin3s7_blk lin3s7_cells
 lin3s7_child lin3s8_bor.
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
    destruct x; cbn [offp] in *; ncases; try (f_equal; rewrite <- IH; f_equal; (first [clear - H H0 H1 Hlt Hv1 Hx l n0 n1 v; (clear - l n v; lia) | clear - H0 H1 Hv1 Hx l n0 n1 v; lia | clear - H0 Hlt Hv1 l n0 n1 v; (clear - l v; lia) | clear; (first [clear - v; lia | clear; lia | lia]) | clear - H H0 Hlt l n0 n1 v; lia | clear - Hlt Hv1 l n0 n1 v; lia | (clear; lia)]));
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
  assert (Hu : usedFN F s k = (G - 2)%N) by (unfold usedFN; rewrite C1, C2; unfold k; (clear - Es Hc Hge Hk Hr1 HvW HvW' k; lia)).
  assert (Hub : (usedFN F s k <= G)%N) by lia.
  destruct (phi_jump_N F s k G l0 n (mk6 *> [S0]^^(N.to_nat H) *> den R' 0inf) HF Hs Hks Hub) as (t1' & _ & Rj).
  assert (EG2 : (G - usedFN F s k = 2)%N) by (clear - Es HG Hge Hu HvW' k; lia).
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
  destruct (roundT_phiN F2 V2 HF2 ltac:((clear - EG2 Es HG Hge Hge2 Hk Hr2 Hu HvW' V2 k; lia)) Hmx2) as [c Hc2].
  assert (Hcell : (N.of_nat (cellsFN F2 V2) + N.of_nat c = N.of_nat (cellsFN F2 (V2 - 1)) + 3)%N).
  { pose proof (roundT_cells _ _ _ _ _ Hc2) as E. unfold cellsFN. (clear - E EG2 Es F2 HG Hge Hu HvW' V2 k; lia). }
  pose proof (cellsA F2 (S P) xm rho2 HP2' Hlt2) as C3. fold V2 in C3. rewrite Hb2 in C3.
  pose proof (cellsA F2 (S P) xm (rho2 - 1) HP2' ltac:((clear - EG2 Es HG Hge Hlt2 Hr2 Hu HvW' k; lia))) as C4. rewrite <- EV2, Hdc2 in C4.
  assert (Ec4 : c = 4%nat) by (clear - C3 C4 EG2 F2 HG Hcell Hu V2 k; lia). subst c.
  pose proof (phiA_digits F P xm (rho - k1) HP HltW') as Ed1. rewrite <- Esk, HbW' in Ed1.
  pose proof (phiA_digits F2 (S P) xm rho2 HP2' Hlt2) as Ed2. fold V2 in Ed2. rewrite Hb2 in Ed2.
  assert (Esn : enc (fst (phiFN F (s - k))) ++ [Tp; T1; T0] = enc (fst (phiFN F2 V2))).
  { rewrite Ed1, Ed2. cbn [fst]. unfold F2. rewrite preD_S, dg_app.
    change [Tp; T1; T0] with (enc [2%nat; 0%nat]). rewrite <- enc_app. f_equal.
    cbn [pdig dg app]. rewrite <- !app_assoc. reflexivity. }
  assert (Et1 : snd (phiFN F2 V2) = t1) by (rewrite Ed2; reflexivity).
  assert (Et1' : snd (phiFN F2 (V2 - 1)) = t1)
    by (rewrite EV2, (phiA_digits F2 (S P) xm (rho2 - 1) HP2' ltac:((clear - EG2 Es HG Hge Hlt2 Hr2 Hu HvW' k; lia))); reflexivity).
  rewrite <- Esn, Et1, Et1' in Hc2.
  destruct (enc_pre F xm W') as (Wt & EWt & He0).
  assert (EX : enc (fst (phiFN F (s - k))) = Tp :: T1 :: Wt) by (rewrite Ed1; exact EWt).
  rewrite EX in Hc2. cbn [app] in Hc2.
  pose proof (contact_end Wt _ 4 He0 Hc2 ltac:(lia)) as HM. rewrite <- EX in HM.
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * N.to_nat k + n) ([S0]^^(N.to_nat (H - 4)) *> den R' 0inf) HM) as Rc.
  apply progress_evstep in Rc.
  split; [exact HF2|]. split; [rewrite EV2; apply (vOf_max F2 (S P)); [exact HP2' | (clear - EG2 Es HG Hge Hlt2 Hr2 Hu HvW' k; lia)]|].
  split.
  { exists (S P). split; [exact HP2'|]. split; [lia|]. split; [reflexivity|]. split; [fold V2; (clear - EG2 Es HG Hge Hge2 Hk Hr2 Hu HvW' V2 k; lia)|].
    split; [reflexivity|]. exists W'. refine (conj Hok2 (conj HnW' (conj _ (conj Ev2 (conj _ (or_introl eq_refl))))));
      [(clear - EG2 HG HlW' Hu k; lia) | rewrite sD_app; cbn [sD dlt]; (clear - EG2 EsD HG Hu k; lia)]. }
  cbn [den]. change ([S1]^^(N.to_nat 6)) with mk6.
  assert (Ets : snd (phiFN F s) = t1) by (rewrite Es, (phiA_digits F P xm (rho - 1) HP ltac:((clear - EG2 HG Hlt HltW' Hr1 Hu HvW' k; lia))); reflexivity).
  assert (Etk : snd (phiFN F (s - k)) = t1) by (rewrite Ed1; reflexivity).
  rewrite Etk, Ets in Rj. rewrite Ets.
  eapply evstep_trans; [apply (without_counter _ _ _ _ Rj)|].
  replace (N.to_nat H) with (4 + N.to_nat (H - 4))%nat by (clear - EG2 HH HvW' k; lia). rewrite <- app_lpow_add.
  change (N.to_nat 2) with 2%nat.
  eapply evstep_trans; [exact Rc|].
  rewrite pushn_den, Et1'.
  replace (3 + (3 * N.to_nat k + n))%nat with (N.to_nat (3 * k1) + n)%nat by (unfold k; (clear - EG2 Es HG Hge Hk Hu HvW' k; lia)).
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
End lin3s8_absorb.

Module lin3e17_word.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3r19_jump lin3s7_blk lin3e9_unit lin3e15_psi.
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
Theorem wcontact U X l n r : Forall (fun x => (x <= 1)%nat) U -> ~ In pBp X ->
  forall w' c e, rnd (X ++ [pDp]) = (w', c, e) ->
  cfgR l n (enc ((2 :: U) ++ dg X ++ [0])%nat) (tc t1 *> [S0]^^2 *> mk6 *> [S0]^^4 *> r) -[tm]->+
  cfgR l (3 + n) (enc (addLast c (2 :: U)%nat ++ dg w' ++ [0%nat])) (tc t1 *> r).
Proof.
  intros HU HX w' c e E.
  pose proof (rndc_carry (X ++ [pDp]) (noBp_snoc X HX)) as Hc. unfold rnd in E. rewrite E in Hc.
  destruct (rndc false (X ++ [pDp])) as [[w1 c1] e1]. destruct Hc as [-> _].
  pose proof (bridge U (X ++ [pDp]) t1 HU (or_intror eq_refl)) as HB. unfold rnd in HB. rewrite E in HB.
  set (Wt := enc (U ++ dg X) ++ [T0]).
  assert (EX : enc ((2 :: U) ++ dg X ++ [0])%nat = Tp :: T1 :: Wt).
  { unfold Wt. rewrite !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc. reflexivity. }
  assert (EY : enc ((2 :: U) ++ dg (X ++ [pDp]) ++ [0])%nat = Tp :: T1 :: Wt ++ [Tp; T1; T0]).
  { unfold Wt. rewrite dg_app. cbn [dg pdig]. rewrite !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc.
    reflexivity. }
  change (enc (2 :: U ++ dg (X ++ [pDp]) ++ [0])%nat) with (enc ((2 :: U) ++ dg (X ++ [pDp]) ++ [0])%nat) in HB.
  rewrite EY in HB.
  assert (He0 : lin3s8_absorb.e0 Wt) by (right; exists (enc (U ++ dg X)); reflexivity).
  pose proof (lin3s8_absorb.contact_end Wt _ 4 He0 HB ltac:(lia)) as HM.
  rewrite EX. exact (mcontact_sound _ _ _ _ _ _ l n r HM).
Qed.
Lemma rndc_NF_nc u : NF u -> forall v cin v' e, rndc cin v = (v', false, e) -> rndc cin (u ++ v) = (u ++ v', false, e).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v cin v' e E; [exact E|].
  cbn [app]. destruct x; cbn in Hx; try discriminate; cbn [rndc]; rewrite (IH _ _ _ _ E); reflexivity.
Qed.
Lemma rnd_gen u y : NF u -> nfz y = true -> rnd (u ++ [y; pDp]) = (u ++ [pinc y; pB], false, true).
Proof. intros Hu Hy. unfold rnd. apply (rndc_NF_nc u Hu). destruct y; cbn in Hy; try discriminate; reflexivity. Qed.
Lemma rnd_ent1 u : NF u -> rnd (u ++ [pB; pDp; pDp]) = (u ++ [pBp; pB; pB], false, true).
Proof. intros Hu. unfold rnd. apply (rndc_NF_nc u Hu). reflexivity. Qed.
Lemma rnd_ent2 u : NF u -> rnd (u ++ [pBp; pB; pB]) = (u ++ [pC; pB; pB], false, false).
Proof. intros Hu. unfold rnd. apply (rndc_NF_nc u Hu). reflexivity. Qed.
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
Theorem cont_gen hb u y H l n rr : NF u -> nfz y = true -> 4 <= H ->
  cfgR l n (reg hb (u ++ [y])) (tc t1 *> [S0]^^2 *> [S1]^^6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->+
  cfgR l (3 + n) (reg hb (u ++ [pinc y; pB])) (tc t1 *> [S0]^^(N.to_nat (H - 4)) *> rr).
Proof.
  intros Hu Hy HH. rewrite (lpow_split 4 H) by exact HH.
  assert (Hnb : ~ In pBp (u ++ [y])).
  { apply NF_noBp. apply Forall_app. split; [exact Hu|]. constructor; [exact Hy|constructor]. }
  pose proof (wcontact [hdd hb] (u ++ [y]) l n ([S0]^^(N.to_nat (H - 4)) *> rr) (hdd_le hb) Hnb) as R.
  rewrite <- app_assoc in R. cbn [app] in R. specialize (R _ _ _ (rnd_gen u y Hu Hy)).
  exact R.
Qed.
Theorem cont_ent hb u H l n rr : NF u -> 4 <= H ->
  cfgR l n (reg hb (u ++ [pB; pDp])) (tc t1 *> [S0]^^2 *> [S1]^^6 *> [S0]^^(N.to_nat H) *> rr) -[tm]->+
  cfgR l (6 + n) (reg hb (u ++ [pC; pB; pB])) (tc t1 *> [S0]^^(N.to_nat (H - 4)) *> rr).
Proof.
  intros Hu HH. rewrite (lpow_split 4 H) by exact HH.
  assert (Hnb : ~ In pBp (u ++ [pB; pDp])).
  { intro Hi. apply in_app_or in Hi as [Hi|[Hi|[Hi|[]]]]; [exact (NF_noBp u Hu Hi)|discriminate|discriminate]. }
  pose proof (wcontact [hdd hb] (u ++ [pB; pDp]) l n ([S0]^^(N.to_nat (H - 4)) *> rr) (hdd_le hb) Hnb) as R.
  rewrite <- app_assoc in R. cbn [app] in R. specialize (R _ _ _ (rnd_ent1 u Hu)).
  eapply progress_trans; [exact R|].
  pose proof (wround [hdd hb] (u ++ [pBp; pB; pB]) t1 l (3 + n) ([S0]^^(N.to_nat (H - 4)) *> rr) (hdd_le hb)
                (or_intror eq_refl) _ _ _ (rnd_ent2 u Hu)) as R2.
  cbn [addLast] in R2. exact R2.
Qed.
Theorem wjump P hb w X D G l n rr : okG w -> okG X -> length w = P -> length X = P -> 1 <= idx w -> 1 <= idx X ->
  (Ev w - Ev X = Z.of_N D)%Z -> 1 <= D -> D <= G ->
  idx X <= idx w /\
  cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
  cfgR l (3 * N.to_nat (idx w - idx X) + n) (reg hb X) (tc t1 *> [S0]^^(N.to_nat (G - D)) *> rr).
Proof.
  intros Hw HX Lw LX H1 H1X HE HD HG.
  set (F := FO P t1). assert (HF : famOK F) by (right; reflexivity).
  destruct (okG_blk w Hw) as (_ & Hlt & _). rewrite Lw in Hlt.
  destruct (okG_blk X HX) as (_ & HltX & _). rewrite LX in HltX.
  destruct (stOf_spec P hb (idx w) Hlt H1) as (_ & _ & _ & Hm).
  destruct (stOf_spec P hb (idx X) HltX H1X) as (_ & _ & _ & HmX).
  pose proof (stOf_psi_G P hb w Hw Lw H1) as Pw. pose proof (stOf_psi_G P hb X HX LX H1X) as PX.
  assert (Hle : idx X <= idx w).
  { destruct (N.le_gt_cases (idx X) (idx w)) as [|Hgt]; [assumption|exfalso].
    pose proof (psi_mono F (stOf P hb (idx X)) (idx X - idx w) HF HmX ltac:(unfold stOf; lia)) as Hmono.
    replace (stOf P hb (idx X) - (idx X - idx w)) with (stOf P hb (idx w)) in Hmono by (unfold stOf; lia).
    fold F in Pw, PX. lia. }
  split; [exact Hle|].
  set (k := idx w - idx X).
  assert (Esk : stOf P hb (idx w) - k = stOf P hb (idx X)) by (unfold stOf, k; lia).
  assert (Hk : k <= stOf P hb (idx w)) by (unfold stOf, k; lia).
  pose proof (used_psi F (stOf P hb (idx w)) k HF Hm Hk) as Hu. rewrite Esk in Hu. fold F in Pw, PX.
  assert (Hused : usedFN F (stOf P hb (idx w)) k = D) by lia.
  destruct (phi_jump_N F (stOf P hb (idx w)) k G l n rr HF Hm Hk ltac:(lia)) as (t & _ & Rj).
  rewrite Esk, Hused in Rj.
  destruct (reg_phi P hb w Hw Lw H1) as [E1 E2]. destruct (reg_phi P hb X HX LX H1X) as [E3 E4].
  fold F in E1, E2, E3, E4. rewrite E1, E2, E3, E4 in Rj.
  apply multistep_evstep_iff. exists t. exact Rj.
Qed.
Lemma offp_S x l : nfz x = true -> offp x (4 * l + 1) <= 4 * offp x l.
Proof. destruct x; cbn [offp nfz]; intro H; try discriminate; lia. Qed.
Lemma idx_cons x v : nfz x = true -> fex v <= valW v -> idx (x :: v) = offp x (LpN (length v)) + idx v.
Proof. intros Hx Hf. unfold idx. cbn [valW fex]. rewrite Hx. lia. Qed.
Lemma okG_fex w : okG w -> fex w <= valW w.
Proof. intro H. exact (proj1 (okG_blk w H)). Qed.
Lemma okG_ext v v' : okG v' -> length v' = S (length v) -> idx v' <= 4 * idx v + 7 -> fex v <= valW v ->
  forall u, NF u -> okG (u ++ v) ->
  okG (u ++ v') /\ idx (u ++ v') <= 4 * idx (u ++ v) + 7 /\ length (u ++ v') = S (length (u ++ v)).
Proof.
  intros Hv' Hl Hi Hf u Hu. induction Hu as [|x u Hx Hu IH]; intro Hok.
  - cbn [app]. auto.
  - cbn [app okG] in Hok. destruct Hok as [Hok Hc]. destruct (IH Hok) as (Hok' & Hi' & Hl').
    pose proof (okG_fex _ Hok) as F1. pose proof (okG_fex _ Hok') as F2.
    cbn [app]. rewrite !idx_cons by assumption. rewrite Hl', LpN_S. cbn [length].
    pose proof (offp_S x (LpN (length (u ++ v))) Hx) as Ho.
    split; [|split; [lia|lia]].
    cbn [okG]. split; [exact Hok'|].
    destruct x; cbn in Hx; try discriminate; try exact I.
    rewrite Hl', LpN_S. lia.
Qed.
Lemma okG_gen u y : NF u -> nfz y = true -> okG (u ++ [y]) ->
  okG (u ++ [pinc y; pB]) /\ length (u ++ [pinc y; pB]) = S (length (u ++ [y])).
Proof.
  intros Hu Hy Hok.
  assert (H0 : okG [pinc y; pB] /\ idx [pinc y; pB] <= 4 * idx [y] + 7 /\ fex [y] <= valW [y]).
  { destruct y; cbn in Hy; try discriminate; vm_compute; repeat split; try discriminate; exact I. }
  destruct H0 as (A & B & C).
  destruct (okG_ext [y] [pinc y; pB] A eq_refl B C u Hu Hok) as (K1 & _ & K3). split; assumption.
Qed.
Lemma okG_ent u : NF u -> okG (u ++ [pB; pDp]) ->
  okG (u ++ [pC; pB; pB]) /\ length (u ++ [pC; pB; pB]) = S (length (u ++ [pB; pDp])).
Proof.
  intros Hu Hok.
  assert (H0 : okG [pC; pB; pB] /\ idx [pC; pB; pB] <= 4 * idx [pB; pDp] + 7 /\ fex [pB; pDp] <= valW [pB; pDp]).
  { vm_compute. repeat split; try discriminate; exact I. }
  destruct H0 as (A & B & C).
  destruct (okG_ext [pB; pDp] [pC; pB; pB] A eq_refl B C u Hu Hok) as (K1 & _ & K3). split; assumption.
Qed.
Lemma Ev_gen u y : NF u -> nfz y = true -> Ev (u ++ [pinc y; pB]) = (4 * Ev (u ++ [y]) - 8)%Z.
Proof.
  intros Hu Hy. rewrite !(Ev_app u) by exact Hu.
  assert (E : Ev [pinc y; pB] = (4 * Ev [y] - 8)%Z) by (destruct y; cbn in Hy; try discriminate; reflexivity).
  rewrite E. cbn [length]. rewrite (Nat2Z.inj_succ 1), Z.pow_succ_r by lia. lia.
Qed.
Lemma Ev_ent u : NF u -> Ev (u ++ [pC; pB; pB]) = (4 * Ev (u ++ [pB; pDp]) - 8)%Z.
Proof.
  intros Hu. rewrite !(Ev_app u) by exact Hu.
  assert (E : Ev [pC; pB; pB] = (4 * Ev [pB; pDp] - 8)%Z) by reflexivity.
  rewrite E. cbn [length]. rewrite (Nat2Z.inj_succ 2), Z.pow_succ_r by lia. lia.
Qed.
Lemma cells_gen u y : nfz y = true -> cellsW (u ++ [pinc y; pB]) = cellsW (u ++ [y]) + 3.
Proof. intro Hy. rewrite !cellsW_app'. destruct y; cbn in Hy; try discriminate; cbn; lia. Qed.
Lemma cells_ent u : cellsW (u ++ [pC; pB; pB]) = cellsW (u ++ [pB; pDp]).
Proof. rewrite !cellsW_app'. reflexivity. Qed.
End lin3e17_word.

Module lin3e19_land.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc lin3e0_fastphi.
Local Open Scope N_scope.
Theorem land F s s' U : famOK F -> s <= maxSN F -> s' <= maxSN F -> 1 <= U ->
  (psi F s' = psi F s - Z.of_N U)%Z -> s' <= s /\ usedFN F s (s - s') = U.
Proof.
  intros HF Hs Hs' HU E.
  assert (H : s' <= s).
  { destruct (N.le_gt_cases s' s) as [H|H]; [exact H|exfalso].
    pose proof (psi_mono F s' (s' - s) HF Hs' ltac:(lia)) as M.
    replace (s' - (s' - s)) with s in M by lia. lia. }
  split; [exact H|].
  pose proof (used_psi F s (s - s') HF Hs ltac:(lia)) as U1. replace (s - (s - s')) with s' in U1 by lia. lia.
Qed.
Definition offO (P : nat) (h : N) : N := offR (FO P tE) h.
Definition hvO (P : nat) (h : N) : N := (1 - h) * 4 ^ N.of_nat (S P).
Definition OSt (P : nat) (h : N) (w : list ps) (s : N) : Prop :=
  (h = 0 \/ h = 1) /\ okW w /\ fzl w = true /\ length w = P /\ (1 <= P)%nat /\ 1 <= valW w /\ s = valW w + offO P h.
Lemma OSt_facts P h w s : OSt P h w s ->
  s <= 2 * LpN P /\ 1 <= s /\ hdF (FO P tE) s = h /\ rrF (FO P tE) s = valW w /\ blkN P (valW w) = w /\
  phiON P s = (2 :: N.to_nat h :: dg w ++ [0])%nat /\
  (psi (FO P tE) s = Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) + Z.of_N (hvO P h) - (4 * Z.of_nat P + 9))%Z.
Proof.
  intros (Hh & Hok & Hf & Hl & HP & H1 & ->).
  destruct (okW_blk w Hok) as [Hlt Hb]. rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (region_ok (FO P tE) h (valW w) HF Hlt H1 ltac:(discriminate) ltac:(intros _; exact Hh))
    as (R1 & R2 & R3 & R4).
  fold (offO P h) in R1, R2, R3, R4. cbn [maxSN] in R4.
  split; [exact R4|]. split; [lia|]. split; [exact R1|]. split; [exact R2|]. split; [exact Hb|].
  split.
  - unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq.
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (valW w + (LpN P + 1)) 0); [lia|].
      destruct (N.leb_spec (valW w + (LpN P + 1)) (LpN P)); [lia|].
      replace (valW w + (LpN P + 1) - LpN P - 1) with (valW w) by lia. rewrite Hb. reflexivity.
    + destruct (N.eqb_spec (valW w + 1) 0); [lia|]. destruct (N.leb_spec (valW w + 1) (LpN P)); [|lia].
      replace (valW w + 1 - 1) with (valW w) by lia. rewrite Hb. reflexivity.
  - rewrite (psi_fam_T (FO P tE) _ HF R4) by (rewrite R2; cbn [levF]; first [exact Hlt | rewrite Hb; exact Hf]).
    rewrite R1, R2, R3. cbn [levF baseF tlen tc length]. rewrite Hb.
    pose proof (LpN_q P) as HL. unfold hvO, offO, offR. cbn [isOdd levF].
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb]; lia.
Qed.
Lemma OSt_land P s h w s' U : s <= 2 * LpN P -> OSt P h w s' -> 1 <= U ->
  (psi (FO P tE) s' = psi (FO P tE) s - Z.of_N U)%Z -> s' <= s /\ usedFN (FO P tE) s (s - s') = U.
Proof.
  intros Hs HS HU E. destruct (OSt_facts _ _ _ _ HS) as (H1 & _).
  exact (land (FO P tE) s s' U (or_introl eq_refl) Hs H1 HU E).
Qed.
Definition ESt (P : nat) (w : list ps) (rho : N) : Prop :=
  okW w /\ fzl w = true /\ length w = P /\ (1 <= P)%nat /\ rho = valW w.
Lemma ESt_facts P w rho : ESt P w rho ->
  rho <= LpN P - 1 /\ phiEN P rho = (2 :: dg w ++ [0])%nat /\
  (psi (FE P tE) rho = Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) - (4 * Z.of_nat P + 8))%Z.
Proof.
  intros (Hok & Hf & Hl & HP & ->).
  destruct (okW_blk w Hok) as [Hlt Hb]. rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FE P tE)) by (left; reflexivity).
  split; [lia|]. split; [unfold phiEN; rewrite blkFast_eq, Hb; reflexivity|].
  rewrite (psi_fam_T (FE P tE) _ HF) by (cbn [maxSN rrF isOdd levF]; first [lia | rewrite Hb; exact Hf]).
  unfold offF. cbn [rrF hdF isOdd levF baseF tlen tc length]. rewrite Hb. lia.
Qed.
End lin3e19_land.

Module lin3e19_step.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc
 lin3e15_psi lin3e17_word lin3e19_land.
Local Open Scope N_scope.
Lemma rts_eqb_refl X : rts_eqb X X = true.
Proof. induction X as [|x X IH]; [reflexivity|]. cbn [rts_eqb]. rewrite IH. destruct x; reflexivity. Qed.
Lemma snoc_word (h : nat) w : enc (2 :: h :: dg w ++ [0])%nat ++ dgt 2 ++ [T0] = enc (2 :: h :: dg (w ++ [pDp]) ++ [0])%nat.
Proof.
  rewrite dg_app. cbn [dg pdig app].
  change (2 :: h :: dg w ++ [0])%nat with (([2; h] ++ dg w) ++ [0])%nat.
  change (2 :: h :: (dg w ++ [0; 2]) ++ [0])%nat with ([2; h] ++ (dg w ++ [0; 2]) ++ [0])%nat.
  rewrite !enc_app, <- !app_assoc. reflexivity.
Qed.
Lemma valW_pos1 x v : nfz x = true -> 1 <= valW (x :: v).
Proof. intro Hx. cbn [valW]. destruct x; cbn in Hx; try discriminate; cbn [offp]; lia. Qed.
Lemma OSt_NF P h w : NF w -> okW w -> length w = P -> (1 <= P)%nat -> (h = 0 \/ h = 1) -> OSt P h w (valW w + offO P h).
Proof.
  intros Hn Hok Hl HP Hh. unfold OSt. repeat split; try assumption; [apply fzl_NF; exact Hn|].
  destruct w as [|x w]; [cbn in Hl; lia|]. inversion Hn; subst. apply valW_pos1. assumption.
Qed.
Lemma OSt_snoc P h w : NF w -> okW w -> length w = P -> (1 <= P)%nat -> (h = 0 \/ h = 1) ->
  OSt (S P) h (w ++ [pDp]) (valW (w ++ [pDp]) + offO (S P) h).
Proof.
  intros Hn Hok Hl HP Hh. unfold OSt. split; [exact Hh|]. split; [apply snoc_ok; auto|].
  split; [apply fzl_Dp; exact Hn|]. split; [rewrite length_app; cbn; lia|]. split; [lia|]. split; [|reflexivity].
  destruct w as [|x w]; [cbn in Hl; lia|]. inversion Hn; subst. cbn [app]. apply valW_pos1. assumption.
Qed.
Theorem stepb_ex P s h wb G H h' w' : OSt P h wb s -> NF w' -> okW w' -> length w' = P -> (h' = 0 \/ h' = 1) -> 3 <= G ->
  Tv w' + hvO P h' + G + 4 * nfrz wb = Tv wb + hvO P h + 2 ->
  let s' := valW w' + offO P h' in let s2 := valW (w' ++ [pDp]) + offO (S P) h' in
  stepb P s G H (s - s', 2%nat, 0%nat, S P, s2) = Some H /\ OSt (S P) h' (w' ++ [pDp]) s2.
Proof.
  intros HS Hn Hok Hl Hh HG E. cbv zeta.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & _ & _ & _ & _ & Hpsi).
  assert (HP : (1 <= P)%nat) by (destruct HS as (_ & _ & _ & _ & HP & _); exact HP).
  pose proof (OSt_NF P h' w' Hn Hok Hl HP Hh) as HS'.
  destruct (OSt_facts _ _ _ _ HS') as (Hs' & _ & _ & _ & _ & Hphi' & Hpsi').
  rewrite (nfrz_NF w' Hn) in Hpsi'.
  assert (Epsi : (psi (FO P tE) (valW w' + offO P h') = psi (FO P tE) s - Z.of_N (G - 2))%Z).
  { lia. }
  assert (HG2 : 1 <= G - 2) by lia.
  destruct (OSt_land P s h' w' _ (G - 2) Hs HS' HG2 Epsi) as [Hle Hu].
  pose proof (OSt_snoc P h' w' Hn Hok Hl HP Hh) as HS2.
  destruct (OSt_facts _ _ _ _ HS2) as (Hs2 & _ & _ & _ & _ & Hphi2 & _).
  split; [|exact HS2].
  set (s' := valW w' + offO P h') in *. set (s2 := valW (w' ++ [pDp]) + offO (S P) h') in *.
  unfold stepb.
  assert (B1 : ((s - s' <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s (s - s') + N.of_nat 2 =? G))%bool = true).
  { rewrite Hu. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | apply N.eqb_eq]; lia. }
  rewrite B1. cbn [iterC]. replace (s - (s - s')) with s' by lia.
  rewrite Hphi', snoc_word, <- Hphi2, rts_eqb_refl. cbn [andb].
  assert (B2 : (s2 <=? 2 * LpN (S P)) = true) by (apply N.leb_le; exact Hs2).
  rewrite B2. cbn [N.of_nat]. replace (0 <=? H) with true by (symmetry; apply N.leb_le; lia).
  cbn [andb]. rewrite N.sub_0_r. reflexivity.
Qed.
Lemma offp_rel x l l' c : nfz x = true -> 1 <= c -> 3 * l' + 1 = c * (3 * l + 1) -> offp x l' <= c * offp x l.
Proof. intros Hx Hc E. destruct x; cbn in Hx; try discriminate; cbn [offp]; nia. Qed.
Lemma xfer_len c u : forall v v' : list ps, 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  3 * LpN (length (u ++ v')) + 1 = c * (3 * LpN (length (u ++ v)) + 1).
Proof.
  induction u as [|x u IH]; intros v v' E; [exact E|]. cbn [app length]. rewrite !LpN_S.
  pose proof (IH v v' E). lia.
Qed.
Lemma valW_xfer c u : NF u -> forall v v', 1 <= c -> 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  valW v' <= c * valW v -> valW (u ++ v') <= c * valW (u ++ v).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v v' Hc E Hv; [exact Hv|]. cbn [app valW].
  pose proof (IH v v' Hc E Hv). pose proof (offp_rel x _ _ c Hx Hc (xfer_len c u v v' E)). lia.
Qed.
Theorem okW_xfer c u : NF u -> forall v v', 1 <= c -> 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  valW v' <= c * valW v -> okW (u ++ v) -> okW v' -> okW (u ++ v').
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v v' Hc E Hv Hok Hok'; [exact Hok'|]. cbn [app okW] in *.
  destruct Hok as [Hok1 Hok2]. split; [exact (IH v v' Hc E Hv Hok1 Hok')|].
  destruct x; cbn in Hx; try discriminate; try exact I.
  pose proof (valW_xfer c u Hu v v' Hc E Hv). pose proof (xfer_len c u v v' E). nia.
Qed.
Lemma okW_final u : NF u -> okW (u ++ [pB; pD; pDp]) -> okW (u ++ [pC; pA; pC; pA; pDp]).
Proof.
  intros Hu Hok. apply (okW_xfer 16 u Hu [pB; pD; pDp]); [lia|reflexivity|vm_compute; discriminate|exact Hok|].
  cbn. repeat split; lia.
Qed.
Lemma dead_word (h : nat) u :
  enc (2 :: h :: dg (u ++ [pB; pDp; pB]) ++ [0])%nat ++ dgt 2 ++ [T0; T1; T0] =
  enc ((2 :: [h]) ++ dg (u ++ [pB; pDp; pB; pDp; pD]) ++ [0])%nat.
Proof.
  rewrite !dg_app. cbn [dg pdig app].
  change (2 :: h :: (dg u ++ [1; 1; 0; 2; 1; 1]) ++ [0])%nat with ([2; h] ++ (dg u ++ [1; 1; 0; 2; 1; 1]) ++ [0])%nat.
  change (2 :: h :: (dg u ++ [1; 1; 0; 2; 1; 1; 0; 2; 0; 1]) ++ [0])%nat
    with ([2; h] ++ (dg u ++ [1; 1; 0; 2; 1; 1; 0; 2; 0; 1]) ++ [0])%nat.
  rewrite !enc_app, <- !app_assoc. reflexivity.
Qed.
Theorem finalb_ex P s h u : OSt P h (u ++ [pB; pD; pDp]) s -> NF u ->
  let sf := valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h in
  finalb P s 6 (1, 2%nat, 3%nat, S (S P), sf) = Some (S (S P), sf, 4%nat) /\
  OSt (S (S P)) h (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HS Hu. cbv zeta.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & Hhd & Hrr & Hblk & _ & _).
  destruct HS as (Hh & Hok & Hf & Hl & HP & Hv1 & Es).
  set (wb := u ++ [pB; pD; pDp]) in *. set (rr := valW wb) in *.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (okW_blk wb Hok) as [Hlt _]. rewrite Hl in Hlt. fold rr in Hlt.
  assert (Hr2 : 2 <= rr).
  { unfold rr, wb. pose proof (valW_app_ge u [pB; pD; pDp]). cbn [valW offp length] in *. cbn [LpN] in *. lia. }
  assert (Hs1' : rrF (FO P tE) (s - 1) = rr - 1 /\ hdF (FO P tE) (s - 1) = h).
  { rewrite Es. unfold rrF, hdF, offO, offR. cbn [isOdd levF]. pose proof (LpN_pos P).
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    - destruct (N.eqb_spec (rr + (LpN P + 1) - 1) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN P + 1) - 1) (LpN P)); [lia|]. split; lia.
    - destruct (N.eqb_spec (rr + 1 - 1) 0); [lia|]. destruct (N.leb_spec (rr + 1 - 1) (LpN P)); [|lia]. split; lia. }
  destruct Hs1' as [Hr1 Hh1].
  assert (U4 : usedFN (FO P tE) s 1 = 4).
  { apply (used_one_4 (FO P tE) s HF Hs); cbn [levF]; rewrite ?Hrr, ?Hblk; try lia; try assumption.
    unfold wb. change (u ++ [pB; pD; pDp]) with (u ++ [pB; pD] ++ [pDp]). rewrite app_assoc, lastP_app. discriminate. }
  assert (Hb1 : blkN P (rr - 1) = u ++ [pB; pDp; pB]).
  { pose proof (blkN_eq P (N.to_nat rr)) as B0. rewrite N2Nat.id, Hblk in B0.
    destruct (rnd_blk P (N.to_nat rr) ltac:(rewrite <- (Nat2N.id (Lp P)), <- LpN_eq; lia)) as [e R].
    rewrite <- B0 in R. unfold wb in R.
    assert (R' : rnd (u ++ [pB; pD; pDp]) = (u ++ [pB; pDp; pB], false, true)).
    { unfold rnd. apply (rndc_NF_nc u Hu). reflexivity. }
    rewrite R' in R. injection R as R _ _.
    pose proof (blkN_eq P (predw P (N.to_nat rr))) as B1. rewrite <- R in B1.
    unfold predw in B1. destruct (Nat.eqb_spec (N.to_nat rr) 0) as [E0|_]; [lia|].
    replace (N.of_nat (N.to_nat rr - 1)) with (rr - 1) in B1 by lia. exact B1. }
  assert (Hphi1 : phiON P (s - 1) = (2 :: N.to_nat h :: dg (u ++ [pB; pDp; pB]) ++ [0])%nat).
  { rewrite Es. unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq. pose proof (LpN_pos P).
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    - destruct (N.eqb_spec (rr + (LpN P + 1) - 1) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN P + 1) - 1) (LpN P)); [lia|].
      replace (rr + (LpN P + 1) - 1 - LpN P - 1) with (rr - 1) by lia. rewrite Hb1. reflexivity.
    - destruct (N.eqb_spec (rr + 1 - 1) 0); [lia|]. destruct (N.leb_spec (rr + 1 - 1) (LpN P)); [|lia].
      replace (rr + 1 - 1 - 1) with (rr - 1) by lia. rewrite Hb1. reflexivity. }
  assert (Hu' : NF (u ++ [pC; pA; pC; pA])) by (apply NF_app; split; [exact Hu | repeat constructor]).
  assert (HSf : OSt (S (S P)) h (u ++ [pC; pA; pC; pA; pDp]) (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h)).
  { unfold OSt. split; [exact Hh|]. split; [apply okW_final; assumption|].
    split; [change (u ++ [pC; pA; pC; pA; pDp]) with (u ++ [pC; pA; pC; pA] ++ [pDp]); rewrite app_assoc; apply fzl_Dp; exact Hu'|].
    split; [unfold wb in Hl; rewrite length_app in *; cbn [length] in *; lia|]. split; [lia|]. split; [|reflexivity].
    pose proof (valW_app_ge u [pC; pA; pC; pA; pDp]). cbn [valW offp length] in *. cbn [LpN] in *. lia. }
  split; [|exact HSf].
  destruct (OSt_facts _ _ _ _ HSf) as (_ & _ & _ & _ & _ & Hphif & _).
  set (sf := valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h) in *.
  unfold finalb.
  assert (B1 : ((1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s 1 + N.of_nat 2 =? 6))%bool = true).
  { rewrite U4. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | reflexivity]; lia. }
  rewrite B1, Hphi1, dead_word.
  assert (HH : Forall (fun x => (x <= 1)%nat) [N.to_nat h]) by (constructor; [destruct Hh as [-> | ->]; cbn; lia | constructor]).
  assert (R1 : rnd (u ++ [pB; pDp; pB; pDp; pD]) = (u ++ [pBp; pA; pBp; pA; pDp], false, true))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  assert (R2 : rnd (u ++ [pBp; pA; pBp; pA; pDp]) = (u ++ [pC; pA; pBp; pA; pDp], false, false))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  assert (R3 : rnd (u ++ [pC; pA; pBp; pA; pDp]) = (u ++ [pC; pA; pC; pA; pDp], false, false))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  pose proof (fun w => bridge [N.to_nat h] w t1 HH (or_intror eq_refl)) as Br.
  cbn [app] in Br |- *. cbn [iterC].
  rewrite (Br (u ++ [pB; pDp; pB; pDp; pD])), R1. cbn [addLast app].
  rewrite (Br (u ++ [pBp; pA; pBp; pA; pDp])), R2. cbn [addLast app].
  rewrite (Br (u ++ [pC; pA; pBp; pA; pDp])), R3. cbn [addLast app].
  rewrite Hphif, rts_eqb_refl. reflexivity.
Qed.
End lin3e19_step.
