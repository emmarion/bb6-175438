(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval
 e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e11_dom lin3e16_child lin3e17_ret lin3e18_geo.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e12_unit2.
Import lin3r_rules lin3k_phi lin3r20_jumpc lin3s7_blk lin3s7_cells.
Local Open Scope N_scope.
Definition wIn (u : list ps) : list ps := u ++ [pB; pD; pDp].
Definition wNF (u : list ps) : list ps := u ++ [pB; pD; pD].
Definition wOut (u : list ps) : list ps := u ++ [pC; pB; pB; pDp].
Lemma Tv_wIn u : Tv (wIn u) = Tv (wNF u).
Proof. unfold wIn, wNF. rewrite !Tv_app. reflexivity. Qed.
Lemma fzl_fz u v : NF u -> NF v -> fzl (u ++ v ++ [pDp]) = true.
Proof. intros Hu Hv. rewrite app_assoc. apply fzl_Dp. apply NF_app. split; assumption. Qed.
Lemma nfrz_fz u v : NF u -> NF v -> nfrz (u ++ v ++ [pDp]) = 1.
Proof. intros Hu Hv. rewrite app_assoc. apply nfrz_Dp. apply NF_app. split; assumption. Qed.
End lin3e12_unit2.

Module lin3e12_inv2.
Import lin3r_rules lin3k_phi lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_unit2 Znumtheory.
Local Open Scope N_scope.
Definition tail3 (w : list ps) : option (list ps) :=
  match rev w with
  | pD :: pD :: pB :: ur => Some (rev ur)
  | _ => None
  end.
Lemma tail3_ok w u : tail3 w = Some u -> w = wNF u.
Proof.
  unfold tail3. intro H.
  destruct (rev w) as [|x1 r1] eqn:Er; [discriminate|]. destruct x1; try discriminate.
  destruct r1 as [|x2 r2]; [discriminate|]. destruct x2; try discriminate.
  destruct r2 as [|x3 ur]; [discriminate|]. destruct x3; try discriminate.
  injection H as <-. rewrite <- (rev_involutive w), Er. cbn [rev]. unfold wNF. rewrite <- !app_assoc. reflexivity.
Qed.
Definition Wok2 (P h : nat) (c : Z) : bool :=
  let Ym := Z.to_N ((AP P + 4 - (c - c mod 4)) mod mZ h) in
  let om := lowW Ym h in
  Nat.leb 3 h && Nat.leb h P && (c mod 4 =? 3)%Z && (Ym mod 4 =? 0) &&
  match tail3 om with
  | Some u =>
    match okS (wIn u), okS (wOut u) with
    | Some (_, s1), Some (_, s2) => (N.of_nat (P - h) <=? s1) && (N.of_nat (P - h) <=? s2)
    | _, _ => false
    end
  | None => false
  end.
End lin3e12_inv2.

Module lin3e9_ret.
Import lin3e9_inv.
Fixpoint gapsR (Bs : list N) (v : side) : side :=
  match Bs with
  | [] => v
  | X :: Bs' => gapsR Bs' ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v)
  end.
Lemma gapsR_app A : forall B v, gapsR (A ++ B) v = gapsR B (gapsR A v).
Proof. induction A as [|X A IH]; intros B v; [reflexivity|]. cbn [app gapsR]. apply IH. Qed.
Lemma gapsR_trail Xs : forall X0 v,
  gapsR (rev (X0 :: Xs)) v = [S0]^^(N.to_nat (X0 - 2)) *> trailR (map (fun X => (X - 2)%N) Xs) ([S1]^^6 *> v).
Proof.
  induction Xs as [|X1 Xs IH]; intros X0 v.
  - reflexivity.
  - change (rev (X0 :: X1 :: Xs)) with (rev (X1 :: Xs) ++ [X0]). rewrite gapsR_app, IH. cbn [gapsR map trailR].
    reflexivity.
Qed.
End lin3e9_ret.

Module lin3e12_ret.
Import lin3b2_rle lin3c3_marker lin3d25_train lin3d27_death lin3e9_unit lin3e9_inv.
Fixpoint trRuns (Hs : list nat) (Rr : list run) : list run :=
  match Hs with
  | [] => Rr
  | H :: Hs' => (S1, 6%N) :: (S0, N.of_nat H) :: trRuns Hs' Rr
  end.
Definition endRuns (g : N) (Rt : list run) : list run :=
  [(S1, 6%N); (S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Lemma trRuns_den Hs Rr r : den (trRuns Hs Rr) r = trainR Hs (den Rr r).
Proof.
  induction Hs as [|H Hs IH]; [reflexivity|]. cbn [trRuns den trainR]. rewrite IH, Nat2N.id. reflexivity.
Qed.
Lemma endRuns_den g Rt r : den (endRuns g Rt) r = mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> den Rt r.
Proof. reflexivity. Qed.
Lemma crossSt_ge P : forall Gs s n G, Forall (fun X => (2 <= X)%N) (fst (fst (fst (crossSt P s n G Gs)))).
Proof.
  induction Gs as [|G2 Gs IH]; intros s n G; cbn [crossSt]; [constructor|]. cbv zeta.
  specialize (IH (exS P (G - bOf (S P) s)) (exN P (G - bOf (S P) s)) (G2 - 4)%N).
  destruct (crossSt P (exS P (G - bOf (S P) s)) (exN P (G - bOf (S P) s)) (G2 - 4) Gs) as [[[Bs s'] n'] Ge].
  cbn [fst] in *. apply Forall_app. split; [exact IH|]. constructor; [lia|constructor].
Qed.
End lin3e12_ret.

Module lin3e17_valb.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi
 lin3e15_cross lin3e17_word lin3e17_abs lin3e17_ddj.
Local Open Scope N_scope.
Definition splitB (Z : list ps) : option (list ps) :=
  match rev Z with
  | pB :: pDp :: pB :: ru => if nfb (rev ru) then Some (rev ru) else None
  | _ => None
  end.
Lemma splitB_ok Z u : splitB Z = Some u -> Z = u ++ [pB; pDp; pB] /\ NF u.
Proof.
  unfold splitB. destruct (rev Z) as [|[] [|[] [|[] ru]]] eqn:E; try discriminate.
  destruct (nfb (rev ru)) eqn:En; [|discriminate]. intro H. injection H as <-.
  split; [|exact (nfb_NF _ En)].
  rewrite <- (rev_involutive Z), E. cbn [rev]. rewrite <- !app_assoc. reflexivity.
Qed.
Definition mergeB (q : nat) (s n G : N) (hs : list N) : option (nat * N * N) :=
  let L := lin3e0_fastphi.LpF q in
  let hb := L <? s in
  let rho := if hb then s - L - 1 else s - 1 in
  if ((2 <=? q)%nat && (1 <=? rho) && (rho <? L))%bool then
    let w := blkFast q rho in
    match absF q (Ev w) w G hs with
    | Some (Zf, Gf) =>
      match splitB Zf with
      | Some u =>
        match okGS (wEof hb u) with
        | Some (l, sl) =>
          let nA := n + cellsW w + absQ G hs - cellsW Zf in
          if ((Gf =? 2) && (62 <=? nA))%bool then Some ((length u + 6)%nat, l - sl - 1, nA + 9) else None
        | None => None
        end
      | None => None
      end
    | None => None
    end
  else None.
Theorem mergeB_ok q s n G hs PE rhoE nE g l rr : mergeB q s n G hs = Some (PE, rhoE, nE) -> 4100 <= g ->
  PE = (q + length hs + 3)%nat /\ rhoE < LpN PE /\
  cfgR l (N.to_nat n) (enc (phiO q (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  cfgR l (N.to_nat nE) (enc (fst (phiFN (FE PE tE) rhoE))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Proof.
  unfold mergeB. cbv zeta. rewrite lin3e0_fastphi.LpF_eq, blkFast_eq.
  set (hb := LpN q <? s). set (rho := if hb then s - LpN q - 1 else s - 1).
  destruct ((2 <=? q)%nat && (1 <=? rho) && (rho <? LpN q))%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb H3]. apply andb_prop in Eb as [H1 H2].
  apply Nat.leb_le in H1. apply N.leb_le in H2. apply N.ltb_lt in H3.
  set (w := blkN q rho).
  assert (Hw : okG w) by (apply blk_okG; exact H3).
  assert (Lw : length w = q) by apply blkN_length.
  assert (Iw : idx w = rho) by (apply idx_blkN; exact H3).
  destruct (absF q (Ev w) w G hs) as [[Zf Gf0]|] eqn:EA; [|discriminate].
  destruct (splitB Zf) as [u|] eqn:ES; [|discriminate].
  destruct (okGS (wEof hb u)) as [[l0 sl]|] eqn:EK; [|discriminate].
  destruct ((Gf0 =? 2) && (62 <=? n + cellsW w + absQ G hs - cellsW Zf))%bool eqn:Ec; [|discriminate].
  apply andb_prop in Ec as [EG Hn]. apply N.eqb_eq in EG. apply N.leb_le in Hn. subst Gf0.
  intros E Hg. injection E as EP Er En.
  destruct (splitB_ok Zf u ES) as [EZ Hu].
  destruct (e17_absorb q w G hs Zf 2 hb l (N.to_nat n) (Dd *> [S0]^^(N.to_nat g) *> rr) H1 Hw Lw ltac:(lia) EA)
    as (KZ & LZ & IZ & _ & n1 & Q & R).
  destruct (okGS_ok _ l0 sl EK) as (HokE & _ & El & Ei).
  assert (LZ' : length u = (q + length hs - 3)%nat).
  { rewrite EZ, length_app in LZ. cbn [length] in LZ. lia. }
  assert (Lu3 : (3 <= q + length hs)%nat).
  { rewrite EZ, length_app in LZ. cbn [length] in LZ. lia. }
  split; [lia|].
  split; [rewrite wE_length in El; replace PE with (length u + 6)%nat by (clear - EP Hn w;lia); (clear - Ei El Er Hn hb w;lia)|].
  destruct (reg_phi q hb w Hw Lw ltac:(lia)) as [E1 _]. rewrite Iw in E1.
  assert (Est : stOf q hb rho = s).
  { revert H2. unfold stOf, offR, rho, hb. cbn [isOdd levF].
    destruct (N.ltb_spec (LpN q) s); cbn [regN N.eqb Pos.eqb]; intro; (clear - H H2 Hn w;lia). }
  rewrite Est in E1. rewrite (proj1 (phiFN_O q s)) in E1. rewrite E1.
  eapply evstep_progress_trans; [exact R|].
  pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu HokE ltac:(lia) Hg) as R2.
  rewrite Nat2N.id in R2. rewrite <- EZ in R2.
  replace (N.to_nat nE) with (N.to_nat (N.of_nat n1 + 9)) by lia.
  replace PE with (length u + 6)%nat by lia.
  replace rhoE with (idx (wEof hb u)) by lia.
  exact R2.
Qed.
End lin3e17_valb.

Module lin3d0_closure.
Import lin3r_round.
Local Open Scope nat_scope.
Definition enc := lin3k_phi.enc.
Lemma fw_walk L : forall W Y, walk L W = Some Y -> lin3w_episodes.fw L W = Y.
Proof.
  induction L as [|t L IH]; intros W Y H; cbn [walk] in H.
  - inversion H. reflexivity.
  - destruct (andb (2 <=? t) (nz W)); [|discriminate]. unfold lin3w_episodes.fw. cbn [fold_left]. apply IH. exact H.
Qed.
Lemma fw_app K1 K2 W : lin3w_episodes.fw (K1 ++ K2) W = lin3w_episodes.fw K2 (lin3w_episodes.fw K1 W).
Proof. unfold lin3w_episodes.fw. apply fold_left_app. Qed.
End lin3d0_closure.

Module lin3e13_turn.
Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3m2_ahalf lin3m1_ucert lin3e9_inv lin3e9_ret.
Local Open Scope nat_scope.
Definition chD (W : list ps) : list nat := 1 :: dg W ++ [0].
Definition chK (W : list ps) : list nat := stk (chD W).
Definition chX (W : list ps) : list rt := enc (2 :: dg W ++ [0]).
Definition resL (l : side) (n : nat) (W : list ps) : side := ls (base l n) (chK W).
Lemma chK_ge2 W : Forall (le 2) (chK W).
Proof.
  unfold chK, stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
  destruct Hx as (y & <- & _). lia.
Qed.
Lemma startsPO'_nz W : lin3w_wipe.startsPO' W = true -> nz W = true.
Proof. destruct W as [|[] W]; cbn; congruence. Qed.
Lemma fw_chunk W V : lin3w_wipe.startsPO' V = true -> lin3w_episodes.fw (chK W) V = chX W ++ tl0 V.
Proof.
  intro HV. apply lin3d0_closure.fw_walk. unfold chK, chX.
  rewrite walk_stk by (try discriminate; apply startsPO'_nz; exact HV). reflexivity.
Qed.
Theorem chunk_walk l n W Ktop W0 r : Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  lin3w_wipe.CHr (resL l n W) Ktop W0 r -[tm]->* cfgR l n (chX W) (rs (tl0 (lin3w_episodes.fw Ktop W0)) r).
Proof.
  intros HK HW.
  assert (E : lin3w_wipe.CHr (resL l n W) Ktop W0 r = lin3w_wipe.CHr (base l n) (Ktop ++ chK W) W0 r).
  { unfold lin3w_wipe.CHr, resL. rewrite lin3s3_ret.ls_app3. reflexivity. }
  rewrite E.
  eapply evstep_trans; [apply lin3w_wipe.walk2_sound; exact HW|].
  rewrite lin3s3_walk.walk2_all by (apply Forall_app; split; [exact HK | apply chK_ge2]).
  cbn [fst snd]. rewrite lin3d0_closure.fw_app, fw_chunk by (apply lin3d38_level0.startsPO'_fw; exact HW).
  unfold cfgR, CHr, lin3w_wipe.CHr. rewrite rs_app. apply evstep_refl.
Qed.
Theorem chunk_round Pb W rho l n r : rnd W = (blk Pb rho, false, true) ->
  cfgR l n (chX W) ([S0]^^4 *> r) -[tm]->+ cfgR l (3 + n) (enc (phiE Pb rho)) r.
Proof.
  intro HR.
  pose proof (bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as HB. rewrite HR in HB.
  cbn [app addLast] in HB.
  exact (roundT_sound _ _ _ _ _ l n r HB).
Qed.
Lemma rs_tl0_rep m R : rs (tl0 (repeat Tp (S m))) R = [S0]^^m *> R.
Proof. cbn [repeat tl0]. rewrite <- (app_nil_r (repeat Tp m)), rs_repP. reflexivity. Qed.
Theorem e13_turnE Pb Wa rhoa na Wb rhob nb l Ktop W0 r0 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> rhoa < Lp Pb ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + g)) *> Z ->
  lin3w_wipe.CHr (resL (resL l nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR l (3 + nb) (enc (phiE Pb rhob)) ([S0]^^(3 * rhoa + na + 2) *> WOv Pb *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr HZ.
  eapply evstep_progress_trans; [apply chunk_walk; assumption|].
  rewrite HZ, zeros_split.
  eapply progress_trans; [exact (chunk_round Pb Wa rhoa _ na _ Ha)|].
  pose proof (bc_ovf_x Pb rhoa (base l nb) (chK Wb) (3 + na) g Z Hr) as R3. cbn [tc Str_app] in R3.
  change (ls (base l nb) (chK Wb)) with (resL l nb Wb) in R3.
  eapply progress_trans; [exact R3|].
  pose proof (chunk_walk l nb Wb [] (repeat Tp (S (3 + (3 * rhoa + (3 + na))))) (WOv Pb *> [S0]^^g *> Z)
                (Forall_nil _) eq_refl) as R4.
  change (lin3w_episodes.fw [] ?x) with x in R4. rewrite rs_tl0_rep in R4.
  eapply evstep_progress_trans; [exact R4|].
  replace (3 + (3 * rhoa + (3 + na))) with (4 + (3 * rhoa + na + 2)) by lia. rewrite zeros_split.
  exact (chunk_round Pb Wb rhob l nb _ Hb).
Qed.
Lemma WOv_D7 Pb X : WOv Pb *> X = D7 (Vpl Pb) (tc tE *> X).
Proof. unfold D7, WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. Qed.
Theorem e13_turn Pb Wa rhoa na Wb rhob nb P1 sf cE U inc lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> rhoa < Lp Pb ->
  ChildCertU Pb rhob (3 * rhoa + na + 2) P1 sf cE U inc ->
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + (cE + G2))) *> Z ->
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (inc + (3 + nb)) (enc (phiO P1 sf)) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr HC HU Hg HZ.
  eapply progress_trans; [exact (e13_turnE Pb Wa rhoa na Wb rhob nb (ls lb K0) Ktop W0 r0 (cE + G2) Z HK HW Ha Hb Hr HZ)|].
  rewrite WOv_D7.
  exact (HC lb K0 (3 + nb) G2 g Z HU Hg).
Qed.
Theorem walk_blocks Bs : forall W r, lin3w_wipe.startsPO' W = true -> Forall (fun X => (2 <= X)%N) Bs ->
  rs (tl0 (lin3w_episodes.fw (btoks Bs) W)) r = gapsR Bs (rs (tl0 W) r).
Proof.
  induction Bs as [|X Bs IH]; intros W r HW HB; [reflexivity|].
  inversion HB as [|x y HX HB']; subst.
  cbn [btoks flat_map app]. fold (btoks Bs).
  change (lin3w_episodes.fw (2 :: N.to_nat X :: btoks Bs) W)
    with (lin3w_episodes.fw (btoks Bs) (wstep (N.to_nat X) (wstep 2 W))).
  rewrite IH by (try exact HB'; apply lin3w_wipe.startsPO'_wstep; lia).
  cbn [gapsR]. f_equal.
  rewrite lin3s3_ret.rs_tl0_wstep by (try lia; apply lin3w_wipe.startsPO'_wstep; lia).
  rewrite lin3s3_ret.rs_tl0_wstep by (try lia; exact HW).
  replace (N.to_nat X - 2) with (N.to_nat (X - 2)) by lia. reflexivity.
Qed.
Theorem e13_trail Ke X0 Xs W0 r0 : Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Forall (fun X => (2 <= X)%N) (X0 :: Xs) ->
  rs (tl0 (lin3w_episodes.fw (Ke ++ btoks (rev (X0 :: Xs))) W0)) r0 =
  [S0]^^(N.to_nat (X0 - 2)) *> trailR (map (fun X => (X - 2)%N) Xs) ([S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HK HW HB. rewrite lin3d0_closure.fw_app.
  rewrite walk_blocks by (try (apply lin3d38_level0.startsPO'_fw; exact HW); apply Forall_rev; exact HB).
  apply gapsR_trail.
Qed.
Lemma btoks_ge2 Bs : Forall (fun X => (2 <= X)%N) Bs -> Forall (le 2) (btoks Bs).
Proof.
  induction 1 as [|X Bs HX _ IH]; [constructor|]. cbn [btoks flat_map app]. fold (btoks Bs).
  constructor; [lia|]. constructor; [lia | exact IH].
Qed.
End lin3e13_turn.

Module lin3e20_carry.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3m2_ahalf lin3m3_child lin3e13_turn.
Lemma carry_run P rho m gbc ct q s inc c gf g2 l r :
 childChk P rho gbc ct = Some (q,s,4%nat,inc,c) ->
 let cost:=(Uout P+Kd P+4)%Z in
 (0<=cost)%Z -> Z.of_nat g2=(Z.of_nat gf-Z.of_nat c-cost)%Z ->
 cfgR l (N.to_nat m) (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat gbc) *> WOv (S P) *> [S0]^^gf *> r)
 -[tm]->+ cfgR l (N.to_nat (inc+m)) (enc (phiON q s))
    (tc t1 *> [S0]^^g2 *> r).
Proof.
 intros C cost U E. unfold cost in U,E.
 pose proof (childChk_run P rho gbc ct q s 4 inc c l [] (N.to_nat m)
   (gf-c) g2 r C ltac:(lia) ltac:(lia)) as Run.
 replace (c+(gf-c))%nat with gf in Run by lia.
 rewrite WOv_D7,N2Nat.inj_add. exact Run.
Qed.
End lin3e20_carry.

Module lin3e20_asc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3m2_ahalf lin3e9_inv lin3e12_place lin3e12_ret lin3e17_ret.
Definition Arr (l0 : side) (Bs : list N) (P : nat) (s n G : N) (R : side) : Q * tape :=
  cfgR (ls l0 (btoks Bs)) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R).
Definition Walk (l0 : side) (Bs : list N) (a : N) (Rr : list run) : Q * tape :=
  ls l0 (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> den Rr 0inf.
Definition ge2 (Bs : list N) : Prop := Forall (fun X => (2 <= X)%N) Bs.
Definition Crosses (P : nat) (s n G : N) (Gs Bs : list N) (s' n' Ge : N) : Prop :=
  ge2 Bs /\ (s' <= 2 * LpN (S P))%N /\
  forall l0 rr,
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
    cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Lemma crosses_nil P s n G : (s <= 2 * LpN (S P))%N -> Crosses P s n G [] [] s n G.
Proof. intro H. split; [constructor|]. split; [exact H|]. intros l0 rr. apply evstep_refl. Qed.
(** a merged register runs over and leaves the mark of a walk *)
Lemma ovf_walk l0 Bs PE rho n G g R : (rho < LpN PE)%N -> (usedFN (FE PE tE) rho rho + N.of_nat (cOv PE) + g = G)%N ->
  cfgR (ls l0 (btoks Bs)) (N.to_nat n) (enc (fst (phiFN (FE PE tE) rho))) (tc tE *> [S0]^^(N.to_nat G) *> den R 0inf) -[tm]->+
  Walk l0 Bs (5 + 3 * rho + n)%N (sRuns (WOv PE) ++ (S0, g) :: R).
Proof.
  intros Hr E. eapply progress_evstep_trans; [exact (ovf_N _ _ _ _ _ _ _ _ Hr E)|].
  unfold Walk, lin3w_wipe.CHr. rewrite sRuns_den, lin3d40_bridge.den_cons1, <- (app_nil_r (repeat Tp _)), rs_repP. cbn [rs].
  replace (N.to_nat (5 + 3 * rho + n)) with (S (S (3 + (3 * N.to_nat rho + N.to_nat n)))) by lia. apply evstep_refl.
Qed.
Lemma place_walk l0 Bs P s n G g Rt :
  1<=P -> placeB P s G=Some g ->
  Arr l0 Bs P s n G (den Rt 0inf) -[tm]->+
  Walk l0 ((6+3*s+n)%N::Bs) (N.of_nat (6*Lp P+2)) (trRuns (dtr P) (endRuns g Rt)).
Proof.
  intros HP EPl.
    pose proof (e12_placeB P s n G g (ls l0 (btoks Bs)) (den Rt 0inf) HP EPl) as Run.
    unfold Arr. eapply progress_evstep_trans; [exact Run|].
    unfold Walk. change (btoks ((6 + 3 * s + n)%N :: Bs)) with ([2; N.to_nat (6 + 3 * s + n)] ++ btoks Bs).
    rewrite ls_app3, trRuns_den, endRuns_den, Nat2N.id.
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia. apply evstep_refl.
Qed.
End lin3e20_asc.

Module lin3e20_zone.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd lin3m2_ahalf lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret
 lin3e17_val lin3e17_valb lin3e17_ret.
Definition lev : Type := (list N * option N * option N)%type.
Definition PEof (P : nat) : nat := (2 * P + 4)%nat.
Definition Pnx (P : nat) : nat := (4 * P + 8)%nat.
Fixpoint trailRuns (Gs : list N) (Rr : list run) : list run :=
  match Gs with [] => Rr | G :: Gs' => (S1, 6%N) :: (S0, G) :: trailRuns Gs' Rr end.
Definition runsA (P : nat) (oa : option N) (Rr : list run) : list run :=
  match oa with None => Rr | Some g => trRuns (dtr P) (endRuns g Rr) end.
Definition runsB (P : nat) (ob : option N) (Rr : list run) : list run :=
  match ob with None => Rr | Some gf => sRuns (WOv (PEof P)) ++ (S0, gf) :: Rr end.
Fixpoint runsZ (P : nat) (z : list lev) (Rt : list run) : list run :=
  match z with
  | [] => Rt
  | (Gs, oa, ob) :: z' => trailRuns Gs (runsA P oa (runsB P ob (runsZ (Pnx P) z' Rt)))
  end.
Definition denZ (P : nat) (z : list lev) (Rt : list run) : side := den (runsZ P z Rt) 0inf.
Lemma trailRuns_den Gs Rr : den (trailRuns Gs Rr) 0inf = trailR Gs (den Rr 0inf).
Proof. induction Gs as [|G Gs IH]; [reflexivity|]. cbn [trailRuns den trailR]. rewrite IH. reflexivity. Qed.
Lemma trailR_app oa : forall ob v, trailR (oa ++ ob) v = trailR oa (trailR ob v).
Proof. induction oa as [|G oa IH]; intros ob v; [reflexivity|]. cbn [app trailR]. rewrite IH. reflexivity. Qed.
Lemma denZ_cons P Gs oa ob z Rt :
  denZ P ((Gs, oa, ob) :: z) Rt = trailR Gs (den (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt))) 0inf).
Proof. exact (trailRuns_den _ _). Qed.
Lemma trailR_one G v : trailR [G] v = [S1]^^6 *> [S0]^^(N.to_nat G) *> v.
Proof. reflexivity. Qed.
Lemma gapsR_cons X Bs v : gapsR (X :: Bs) v = gapsR Bs ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v).
Proof. reflexivity. Qed.
Fixpoint newGs (Bs : list N) (Y : N) : N * list N :=
  match Bs with
  | [] => (Y, [])
  | X :: Bs' => let '(X1, gs) := newGs Bs' X in (X1, gs ++ [(Y - 2)%N])
  end.
Lemma gapsR_new Bs : forall Y v,
  gapsR Bs ([S0]^^(N.to_nat (Y - 2)) *> v) = [S0]^^(N.to_nat (fst (newGs Bs Y) - 2)) *> trailR (snd (newGs Bs Y)) v.
Proof.
  induction Bs as [|X Bs IH]; intros Y v; [reflexivity|].
  cbn [gapsR newGs]. specialize (IH X ([S1]^^6 *> [S0]^^(N.to_nat (Y - 2)) *> v)).
  destruct (newGs Bs X) as [X1 gs]. cbn [fst snd] in *. rewrite IH, trailR_app. reflexivity.
Qed.
Section Asc.
Lemma denA_some P g Rr : 1 <= P ->
  den (runsA P (Some g) Rr) 0inf = trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> den Rr 0inf).
Proof. intro HP. unfold runsA. rewrite trRuns_den, endRuns_den. apply (dts_train P _ HP). Qed.
End Asc.
Definition merges p s n G i m :=
 (i<LpN (PEof p))%N /\ forall g l rr, (4100<=g)%N ->
 cfgR l (N.to_nat n) (lin3k_phi.enc (phiO (S p) (N.to_nat s)))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
 cfgR l (N.to_nat m) (lin3k_phi.enc (fst (phiFN (FE (PEof p) tE) i))) (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Lemma raw_merge P a b G i m :
 mergeB (S P) a b G (dtsN P)=Some (PEof P,i,m) -> merges P a b G i m.
Proof.
 intro M. split.
 - exact (proj1 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(lia)))).
 - intros g l r H. exact (proj2 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ g l r M H))).
Qed.
End lin3e20_zone.

Module lin3e11_inv.
Import lin3b1_jump lin3r13_tlaw lin3e8_arith lin3e9_unit lin3e9_inv.
Local Open Scope Z_scope.
Definition gapsOf (P : nat) (rs : list Z) : list N := map (fun r => Z.to_N (KR P + 4 - 3 * r)) rs.
Lemma AP_top P : (1 <= P)%nat -> AP P + 10 <= 2 * 4 ^ Z.of_nat (S P).
Proof. intro HP. rewrite (AP_closed P HP), <- (LpN_Z P). lia. Qed.
Lemma RangeZ_of P r : (1 <= P)%nat -> Z.of_N (RloN P) <= r -> r <= AP P + 1 -> RangeZ P r.
Proof. intros HP H1 H2. pose proof (AP_top P HP). unfold RangeZ. lia. Qed.
Lemma gap_big P r : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> RangeZ P r -> 4100 <= KR P + 4 - 3 * r.
Proof.
  intros HP HL (_ & H1 & _).
  assert (HK : KR P = 3 * AP P + 3 * Z.of_N (scN P) + 32) by (rewrite (KR_KU P HP); reflexivity).
  unfold scN in HK. lia.
Qed.
Lemma gz_gapsOf P rs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  map gz (gapsOf P rs) = map (gOut (KR P)) rs.
Proof.
  intros HP HL H. unfold gapsOf. rewrite map_map. induction H as [|r rs Hr _ IH]; [reflexivity|].
  cbn [map]. rewrite IH. f_equal. pose proof (gap_big P r HP HL Hr). unfold gz, gOut. rewrite Z2N.id by lia. lia.
Qed.
Lemma GapOK_gapsOf P h c rs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  Forall (fun r => r mod mZ h = c) rs -> Forall (GapOK P h c) (gapsOf P rs).
Proof.
  intros HP HL H. unfold gapsOf. induction H as [|r rs Hr _ IH]; intro Hc; [constructor|].
  cbn [map]. constructor; [|apply IH; exact (Forall_inv_tail Hc)].
  pose proof (gap_big P r HP HL Hr) as Hb. split; [lia|]. rewrite Z2N.id by lia.
  replace (KR P + 4 - 3 * r) with (KR P + 6 - 3 * r - 2) by lia. apply block_res. exact (Forall_inv Hc).
Qed.
Lemma Forall_removelast {A} (Q : A -> Prop) l : Forall Q l -> Forall Q (removelast l).
Proof.
  induction 1 as [|x l Hx Hl IH]; [constructor|]. destruct l as [|y l]; [constructor|].
  change (removelast (x :: y :: l)) with (x :: removelast (y :: l)). constructor; assumption.
Qed.
Lemma removelast_length {A} (l : list A) : length (removelast l) = pred (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. destruct l as [|y l]; [reflexivity|].
  change (removelast (x :: y :: l)) with (x :: removelast (y :: l)). cbn [length] in *. rewrite IH. reflexivity.
Qed.
Lemma trR_snoc K l : forall r g, removelast (trR K r (l ++ [g])) = trR K r l.
Proof.
  induction l as [|x l IH]; intros r g; [reflexivity|]. cbn [app trR].
  destruct (trR K (x + 4 * r - K) (l ++ [g])) eqn:E; [exfalso; exact (trR_ne _ _ _ E)|].
  rewrite <- E. change (removelast (r :: trR K (x + 4 * r - K) (l ++ [g]))) with
    (match trR K (x + 4 * r - K) (l ++ [g]) with [] => [] | _ :: _ => r :: removelast (trR K (x + 4 * r - K) (l ++ [g])) end).
  rewrite E. rewrite <- E, IH. reflexivity.
Qed.
End lin3e11_inv.

Module lin3e13_cycle.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3e9_unit lin3e9_inv lin3e11_inv lin3e13_turn.
Lemma gaps_ge2 P rs Xs : (1 <= P)%nat -> (1400 <= 2 * LpN P)%N -> Forall (RangeZ P) rs ->
  map (fun X => (X - 2)%N) Xs = gapsOf P rs -> Forall (fun X => (2 <= X)%N) Xs.
Proof.
  intros HP HL Hr. revert Xs. induction Hr as [|r rs Hr0 _ IH]; intros Xs E.
  - destruct Xs; [constructor|discriminate].
  - destruct Xs as [|X Xs]; [discriminate|]. cbn [map gapsOf] in E. injection E as E1 E2.
    constructor; [|apply IH; exact E2].
    pose proof (gap_big P r HP HL Hr0) as Hg.
    assert (E3 : (Z.of_N (X - 2) = KR P + 4 - 3 * r)%Z) by (rewrite E1; apply Z2N.id; lia). lia.
Qed.
Theorem e13_turn_chk P0 Wa rhoa na Wb (rho gbc : N) nb ct P1 (sf : N) uf (inc : N) cE lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk (S P0) rhoa, false, true) -> rnd Wb = (blk (S P0) (N.to_nat rho), false, true) ->
  (rhoa < Lp (S P0))%nat -> N.to_nat gbc = (3 * rhoa + na + 2)%nat ->
  lin3m3_child.childChk P0 rho gbc ct = Some (P1, sf, uf, inc, cE) ->
  let U := (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z in
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + cOv (S P0) + (cE + G2))) *> Z ->
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (N.to_nat inc + (3 + nb)) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr Eg HC U HU Hg HZ.
  pose proof (lin3m3_child.childChk_cert P0 rho gbc ct P1 sf uf inc cE HC) as Cert. rewrite Eg in Cert.
  exact (e13_turn (S P0) Wa rhoa na Wb (N.to_nat rho) nb P1 (N.to_nat sf) cE U (N.to_nat inc) lb K0 Ktop W0 r0 G2 g Z
           HK HW Ha Hb Hr Cert HU Hg HZ).
Qed.
End lin3e13_cycle.

Module lin3e16_turn.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3r13_psi lin3r19_jump lin3e9_unit lin3e13_turn lin3e13_cycle
 lin3e16_child.
Theorem e16_turn P0 Wa rhoa na Wb (rho gbc : N) nb ct P1 (sf : N) uf (inc : N) cEc lb K0 Ktop W0 r0 G2 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk (S P0) rhoa, false, true) -> rnd Wb = (blk (S P0) (N.to_nat rho), false, true) ->
  (rhoa < Lp (S P0))%nat -> N.to_nat gbc = (3 * rhoa + na + 2)%nat ->
  lin3m3_child.childChk P0 rho gbc ct = Some (P1, sf, uf, inc, cEc) -> (sf <= 2 * LpN P1)%N ->
  let U := (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat uf)%Z in
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + cOv (S P0) + (cEc + G2))) *> Z ->
  P1 = (2 * P0 + 3)%nat /\
  (15 * psi (FO P1 tE) sf =
     22 * FF P0 ^ 2 - 120 * (Z.of_nat P0 + 3) * (FF P0 + 1) - 127
     - 30 * FF P0 * (psi (FE (S P0) tE) rho - Z.of_N gbc) - 15 * (Z.of_nat uf - 4))%Z /\
  (3 * (Z.of_N inc + cO P1 sf) =
     3 * cE (S P0) rho + 3 * Z.of_N gbc + 2 * FF P0 + 12 * Z.of_nat P0 + 43 + 3 * Z.of_nat uf)%Z /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) Ktop W0 r0 -[tm]->+
  cfgR (ls lb K0) (N.to_nat inc + (3 + nb)) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hb Hr Eg HC Hsf U HU Hg HZ.
  destruct (child_value _ _ _ _ _ _ _ _ _ HC Hsf) as (E1 & E2 & E3).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  exact (e13_turn_chk P0 Wa rhoa na Wb rho gbc nb ct P1 sf uf inc cEc lb K0 Ktop W0 r0 G2 g Z HK HW Ha Hb Hr Eg HC HU Hg HZ).
Qed.
Lemma psi_t1 q s : psi (FO q t1) s = (psi (FO q tE) s - 1)%Z.
Proof. unfold psi, cellsFN. cbn [phiFN fst snd tlen tc length]. lia. Qed.
Lemma bOf_psi q s : (s <= 2 * LpN q)%N ->
  Z.of_N (bOf q s) = (psi (FO q tE) s - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q))%Z.
Proof.
  intro Hs. unfold bOf. pose proof (used_psi (FO q t1) s s (or_intror eq_refl) Hs ltac:(lia)) as E.
  rewrite N.sub_diag, !psi_t1 in E. lia.
Qed.
Lemma usedF_psi Pb rho : (rho < Lp Pb)%nat ->
  Z.of_nat (usedF (FE Pb tE) rho rho) = (psi (FE Pb tE) (N.of_nat rho) - psi (FE Pb tE) 0)%Z.
Proof.
  intro Hr. pose proof (used_psi (FE Pb tE) (N.of_nat rho) (N.of_nat rho) (or_introl eq_refl)
                          ltac:(cbn [maxSN]; rewrite LpN_eq; lia) ltac:(lia)) as E.
  rewrite usedFN_eq, N.sub_diag, nat_N_Z in E. exact E.
Qed.
Section Reservoir.
Variable (P0:nat).
Variables (c1 kp kc : Z).
Variable cEc : nat.
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Local Open Scope Z_scope.
Definition Chunk (W : list ps) (rho n : nat) : Prop :=
  rnd W = (blk Pb rho, false, true) /\ (rho < Lp Pb)%nat /\
  2 * Z.of_nat n = 3 * Z.of_nat rho - kp /\ cE Pb (N.of_nat rho) = kc.
Let F := FF P0.
Definition CD15 : Z := 22 * F ^ 2 - 120 * (Z.of_nat P0 + 3) * (F + 1) - 127.
Definition PO30 (x : Z) : Z := 2 * CD15 - 30 * F * (87 * x + 6 * c1 - 2 * kc + kp - 4).
Definition L30 (x : Z) : Z := PO30 x + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 20 * F + 120 * Z.of_nat P0 + 700.
Definition U16 : Z := lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + 4.
Definition KK : Z := Z.of_nat (cOv Pb) + Z.of_nat cEc + U16 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)).
Definition R30 (x0 : Z) : Z :=
  L30 x0 - 90 * (256 * x0 + 17 * c1) + 30 * kc + 30 * psi (FE Pb tE) 0 - 30 * KK - PO30 (256 * x0 + 17 * c1)
  + 30 * psi (FO (S P) tE) 0.
Lemma R30_aff x0 : R30 x0 = R30 0 + 22185 * (30 * F - 1) * x0.
Proof. unfold R30, L30, PO30. ring. Qed.
Theorem arrival30 Wa rhoa na Wb rhob nb ct P1 sf inc :
  Chunk Wa rhoa na -> Chunk Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (P1, sf, 4%nat, inc, cEc) ->
  (sf <= 2 * LpN P1)%N ->
  P1 = S P /\ 30 * psi (FO (S P) tE) sf = PO30 (Z.of_nat rhoa) /\
  30 * (3 * Z.of_N sf + Z.of_N inc + 3 + Z.of_nat nb) = L30 (Z.of_nat rhoa).
Proof.
  intros (_ & _ & Hna & _) (_ & _ & Hnb & Hcb) Hrb HC Hsf.
  destruct (child_value _ _ _ _ _ _ _ _ _ HC Hsf) as (E1 & E2 & E3).
  assert (EP : P1 = S P) by (unfold P; lia). clear E1. subst P1. split; [reflexivity|].
  change (Z.of_nat 4) with 4 in E2, E3.
  assert (EpE : psi (FE (S P0) tE) (N.of_nat rhob) = 3 * Z.of_nat rhob - kc).
  { rewrite psiE_cells. fold Pb. rewrite Hcb. lia. }
  fold Pb in E3. rewrite Hcb in E3.
  remember (psi (FE (S P0) tE) (N.of_nat rhob)) as pE. remember (Z.of_N (N.of_nat (3 * rhoa + na + 2))) as gb.
  set (pO := psi (FO (S P) tE) sf) in *.
  assert (E : 2 * (pE - gb) = 87 * Z.of_nat rhoa + 6 * c1 - 2 * kc + kp - 4) by lia.
  assert (EO : 30 * pO = PO30 (Z.of_nat rhoa)).
  { unfold PO30, CD15. rewrite <- E. replace (30 * pO) with (2 * (15 * pO)) by ring. rewrite E2. unfold F. ring. }
  split; [exact EO|].
  pose proof (psiO_cells (S P) sf) as EC. fold pO in EC. unfold L30. rewrite <- EO. unfold F. lia.
Qed.
Theorem r0_30 x0 rhoa sf (X0 gz : Z) : Z.of_nat rhoa = 256 * x0 + 17 * c1 ->
  (rhoa < Lp Pb)%nat -> cE Pb (N.of_nat rhoa) = kc ->
  30 * (X0 - 6) = L30 x0 -> 30 * psi (FO (S P) tE) sf = PO30 (Z.of_nat rhoa) -> (sf <= 2 * LpN (S P))%N ->
  gz = X0 - 2 - 4 - Z.of_nat (usedF (FE Pb tE) rhoa rhoa) - Z.of_nat (cOv Pb) - Z.of_nat cEc - U16 ->
  30 * (gz - Z.of_N (bOf (S P) sf)) = R30 x0.
Proof.
  intros Hx Hr Hc HX HO Hsf ->. rewrite (bOf_psi _ _ Hsf), (usedF_psi _ _ Hr), psiE_cells, Hc, nat_N_Z.
  unfold R30, KK. rewrite <- Hx, <- HO, <- HX. ring.
Qed.
End Reservoir.
End lin3e16_turn.

Module lin3e27_merge.
Import lin3t_round lin3b1_jump lin3r13_psi lin3r20_round lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e17_law lin3e17_bval.
Lemma psiE_Ev PE w : okG w -> length w = PE ->
  psi (FE PE tE) (idx w) = (Ev w - 4 * Z.of_nat PE - 8)%Z.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  pose proof (psi_fam_G (FE PE tE) (idx w) (or_introl eq_refl)) as E. cbn [maxSN levF] in E.
  unfold rrF in E. cbn [isOdd levF] in E. rewrite Hb in E. specialize (E ltac:(clear - Hlt;lia) Hlt).
  rewrite E. unfold offF, rrF, hdF, baseF. cbn [isOdd tlen tc length]. lia.
Qed.
Definition Cw (q : nat) (hb : bool) : Z :=
  (psi (FO q tE) 0 - Z.of_nat (lin3s3_fdesc.usedEndF q t1) - Z.of_nat (cQ q) - 1 - Kc (FO q t1) (regN hb))%Z.
Definition OGc (q : nat) (K : Z) (hb : bool) : Z :=
  (- (32 * 4 ^ Z.of_nat (q - 1) + 1) * (K + Cw q hb) + K - 3 * Z.of_N (offR (FO q t1) (regN hb)) + CB q (hdd hb))%Z.
Definition PEc (q : nat) (K : Z) (hb : bool) : Z :=
  (- 32 * (4 ^ Z.of_nat (q - 1) * (K + Cw q hb) - cK (q - 1)) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (Z.of_nat (hdd hb) + 1)
   + 12 - 4 * Z.of_nat (2 * q + 2) - 8)%Z.
End lin3e27_merge.

Module lin3e12_cls3.
Import lin3r_rules lin3t_round lin3k_phi lin3r6_sym lin3r8_sym lin3r8_tab lin3r15_cont lin3r16_win.
Definition cz3 : cls := mkC 8%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 85; PW8 68; PK8; PW8 23; PS8; PW8 98; PW8 13; PK8; PW8 23; PS8; PW8 69; PW8 32; PW8 13; PK8; PW8 23; PS8; PW8 69; PW8 10; PK8; PW8 23; PS8; PW8 16; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 13%N; Kv S0 1%nat 4%N 16%N]) 588%N 0%nat.
Lemma cz3_ok : tabOK [cz3] = true. Proof. vm_compute. reflexivity. Qed.
Definition pz3 : rpd :=
  RP [2%nat] [0; 0; 1; 0; 1; 0; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 25 10
     [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat t1 [] [Kv S0 1 4 16].
Lemma cz3_rp : rpOf cz3 = Some pz3.
Proof. vm_compute. reflexivity. Qed.
Lemma cz3_bnd : cB cz3 = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cz3_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 1; 0; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 15)) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 12)) *> rr).
Proof.
  intros Hc Hx HU. refine (class_run [cz3] cz3 pz3 15 4 12 l c x U rr _ cz3_ok (or_introl eq_refl) cz3_rp cz3_bnd eq_refl eq_refl eq_refl Hc Hx HU _).
  cbn [pz3 pRI semL8 fold_right semI8]. unfold xv. cbn [ex]. rewrite N.add_0_r, N.sub_0_r. reflexivity.
Qed.
End lin3e12_cls3.

Module lin3e12_unit3.
Import lin3k_phi.
Local Open Scope N_scope.
Definition xdy (y : ps) : nat := match y with lin3k_phi.pA => 1%nat | _ => 0%nat end.
End lin3e12_unit3.

Module lin3e15_inst.
Import Znumtheory lin3k_phi lin3s7_blk lin3e9_unit lin3e12_cls lin3e12_cls3 lin3e12_unit3 lin3e15_psi lin3e15_ucls lin3e15_cross.
Local Open Scope N_scope.
Definition uc110 (b : ps) : ucl := mkU 1 [b] (outP b) 6 4.
Definition ucfz : ucl := mkU 3 [pB; pD; pDp] [pC; pB; pB; pDp] 102 100.
Definition ucz3 (y : ps) : ucl := mkU 3 [y; pD; pD; pD] [y; pD; pD; pD; pC] 15 12.
Definition allcls : list ucl := [uc110 pB; uc110 pD; ucfz; ucz3 lin3k_phi.pA; ucz3 pC].
Lemma allcls_uOK : forallb (fun c => uOK c && (ue c <=? 4096)) allcls = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Forall_snoc1 (U : list nat) (d : nat) : Forall (fun d => (d <= 1)%nat) U -> (d <= 1)%nat ->
  Forall (fun d => (d <= 1)%nat) (U ++ [d]).
Proof. intros H Hd. apply Forall_app. split; [exact H|]. constructor; [exact Hd|constructor]. Qed.
Lemma uc110_run b : b = pB \/ b = pD -> URun (uc110 b).
Proof.
  intros Hb l n x U rr Hn Hx HU. cbn [uc110 ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [xdig b])).
  { apply Forall_snoc1; [exact HU|]. destruct Hb as [->| ->]; cbn; lia. }
  pose proof (c110_run l n x (U ++ [xdig b]) rr Hn Hx HU') as R.
  replace ([2%nat] ++ U ++ dg [b] ++ [0%nat]) with ([2%nat] ++ (U ++ [xdig b]) ++ [1%nat; 0%nat])
    by (destruct Hb as [->| ->]; cbn [dg outP xdig app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg (outP b) ++ [0%nat]) with ([2%nat] ++ (U ++ [xdig b]) ++ [0; 0; 0; 0]%nat)
    by (destruct Hb as [->| ->]; cbn [dg outP xdig app]; rewrite <- !app_assoc; reflexivity).
  exact R.
Qed.
Lemma ucfz_run : URun ucfz.
Proof.
  intros l n x U rr Hn Hx HU. exact (cfz_run l n x U rr Hn Hx HU).
Qed.
Lemma ucz3_run y : y = lin3k_phi.pA \/ y = pC -> URun (ucz3 y).
Proof.
  intros Hy l n x U rr Hn Hx HU. cbn [ucz3 ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [xdy y])).
  { apply Forall_snoc1; [exact HU|]. destruct Hy as [->| ->]; cbn; lia. }
  pose proof (cz3_run l n x (U ++ [xdy y]) rr Hn Hx HU') as R.
  replace ([2%nat] ++ U ++ dg [y; pD; pD; pD] ++ [0%nat]) with ([2%nat] ++ (U ++ [xdy y]) ++ [0; 0; 1; 0; 1; 0; 1; 0]%nat)
    by (destruct Hy as [->| ->]; cbn [dg xdy app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [y; pD; pD; pD; pC] ++ [0%nat])
    with ([2%nat] ++ (U ++ [xdy y]) ++ [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat)
    by (destruct Hy as [->| ->]; cbn [dg xdy app]; rewrite <- !app_assoc; reflexivity).
  exact R.
Qed.
Theorem allcls_ok : clsOK allcls.
Proof.
  intros c Hin. pose proof allcls_uOK as HB. rewrite forallb_forall in HB. specialize (HB c Hin).
  apply andb_prop in HB as [H1 H2]. apply N.leb_le in H2. split; [exact H1|]. split; [exact H2|].
  cbn [allcls In] in Hin. destruct Hin as [<-|[<-|[<-|[<-|[<-|[]]]]]].
  - apply uc110_run. left. reflexivity.
  - apply uc110_run. right. reflexivity.
  - exact ucfz_run.
  - apply ucz3_run. left. reflexivity.
  - apply ucz3_run. right. reflexivity.
Qed.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3s3_fdesc lin3s3_ret lin3r20_round lin3r20_jumpc lin3e8_arith lin3e9_inv.
Section Unit.
Variable P : nat.
Hypothesis HP : (1 <= P)%nat.
Theorem e9_child r : LandP P r ->
  exS P r <= 2 * LpN (S P) /\ 65 <= exN P r /\
    (3 * Z.of_N (exS P r) + Z.of_N (exN P r) + 3 * Z.of_N r = KU P)%Z /\
    (Z.of_N (bOf (S P) (exS P r)) = KR P - 4 * Z.of_N r)%Z /\
    forall l G2 rr, 4096 <= G2 ->
      cfgR l 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat r) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
      cfgR l (N.to_nat (exN P r)) (enc (phiO (S P) (N.to_nat (exS P r)))) (tc t1 *> [S0]^^(N.to_nat (G2 - 4)) *> rr).
(* The two one-digit landings are instances of the generic register
   transition.  Once the incoming slot is identified, conservation of
   3s+n fixes the outgoing state without a second simulation. *)
Proof.
  intros (H4 & Lo & Pos & Top & Mod & u & b & Word & B & In & Out).
  set (Y:=Z.to_N (Y1 P r)) in *.
  set (M:=4^N.of_nat (S P)).
  set (hb:=M<=?Y).
  assert (V:Z.of_N Y=Y1 P r) by (unfold Y;apply Z2N.id;exact Pos).
  assert (D:Y mod 4=0) by (apply N2Z.inj;rewrite N2Z.inj_mod,V;exact Mod).
  assert (W:LandW (uc110 b) P r u hb).
  { refine (land_low (uc110 b) P r Y u [b] H4 _ D _ Word eq_refl eq_refl _
               (okW_okG _ In) (okW_okG _ Out)).
    - unfold RloG,RloN in *. change (ub (uc110 b)) with 1. lia.
    - assert (Z.of_N M=(4^Z.of_nat (S P))%Z)
        by (unfold M;rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
      fold M. lia.
    - replace (uD (uc110 b)) with 0%Z by (destruct B as [->| ->];reflexivity). lia. }
  assert (OK:uOK (uc110 b)=true) by (destruct B as [->| ->];reflexivity).
  destruct (eG_child_w (uc110 b) OK (uc110_run b B) P HP r u hb W)
    as (S1 & N1 & Mass & Price & Run).
  assert (Slot:slG (uc110 b) P u hb=slOf P r).
  { unfold slG,slOf. cbv zeta. fold Y M hb. rewrite Word.
    change (uvi (uc110 b)) with [b]. rewrite idx_okW by exact In.
    pose proof (Tv_lowW Y P) as T. rewrite Word,D,N.add_0_r in T. fold M in T.
    rewrite <-T,<-T_rel,N.mul_comm,N.div_mul by lia. reflexivity. }
  assert (Count:exNG (uc110 b) P u hb=exN P r).
  { unfold exNG,exN. rewrite Slot. change (udc (uc110 b)) with 6. lia. }
  rewrite Count in N1,Mass,Run.
  assert (State:exSG (uc110 b) P u hb=exS P r).
  { pose proof (N.div_mod r 4 ltac:(lia)) as R. rewrite H4 in R.
    unfold exS,exN,KU in *. fold Y. unfold Y1 in V. clear - R Mass N1 V. lia. }
  rewrite State in S1,Mass,Price,Run.
  change (ue (uc110 b)) with 4 in Price,Run.
  split;[exact S1|]. split;[exact N1|]. split;[exact Mass|].
  split;[clear - Price;lia|exact Run].
Qed.
Theorem e9_unit s n G G2 l0 rr : s <= 2 * LpN (S P) -> bOf (S P) s <= G -> LandP P (G - bOf (S P) s) -> 4096 <= G2 ->
  let r := G - bOf (S P) s in
  exS P r <= 2 * LpN (S P) /\ 65 <= exN P r /\
    (3 * Z.of_N (exS P r) + Z.of_N (exN P r) + 3 * Z.of_N r = KU P)%Z /\
    (Z.of_N (bOf (S P) (exS P r)) = KR P - 4 * Z.of_N r)%Z /\
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
         (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
    cfgR (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) (N.to_nat (exN P r)) (enc (phiO (S P) (N.to_nat (exS P r))))
         (tc t1 *> [S0]^^(N.to_nat (G2 - 4)) *> rr).
Proof.
  intros Hs Hb HL HG2 r.
  destruct (e9_child _ HL) as (Hs' & Hn' & HU & HR & Run).
  split; [exact Hs'|]. split; [exact Hn'|]. split; [exact HU|]. split; [exact HR|].
  pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
  destruct (flevel_spec (S P) t1 s G _ l0 (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat G2) *> rr)
              (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
  eapply evstep_trans; [exact R1|].
  replace (S P - 1)%nat with P by lia.
  exact (Run _ G2 rr HG2).
Qed.
End Unit.
Theorem e9_cross P : (1 <= P)%nat -> forall Gs s n G l0 rr, s <= 2 * LpN (S P) ->
  CrossZ P (Z.of_N G - Z.of_N (bOf (S P) s)) Gs ->
  let '(Bs, s', n', Ge) := crossSt P s n G Gs in
  s' <= 2 * LpN (S P) /\
  (Z.of_N Ge - Z.of_N (bOf (S P) s') = rAt (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))%Z /\
  (map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
     Z.of_N (6 + 3 * s + n) ::
       map (fun r => KU P + 6 - 3 * r)%Z (removelast (trR (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs)))) /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Proof.
  intro HP. induction Gs as [|G2 Gs IH]; intros s n G l0 rr Hs HC.
  - cbn [crossSt map rAt trR removelast rev app btoks flat_map ls trailR].
    split; [exact Hs|]. split; [reflexivity|]. split; [reflexivity|]. apply evstep_refl.
  - cbn [CrossZ] in HC. destruct HC as (H0 & HL & HG2 & HC).
    assert (Hb : bOf (S P) s <= G) by lia.
    assert (Er : Z.to_N (Z.of_N G - Z.of_N (bOf (S P) s)) = G - bOf (S P) s) by lia.
    rewrite Er in HL.
    destruct (e9_unit P HP s n G G2 l0 (trailR Gs rr) Hs Hb HL HG2) as (Hs1 & _ & HU & HR & Run).
    cbn [crossSt]. cbv zeta.
    set (r := G - bOf (S P) s) in *. set (s1 := exS P r) in *. set (n1 := exN P r) in *.
    assert (Erz : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z) by (unfold r; lia).
    assert (Enext : (gz G2 + 4 * (Z.of_N G - Z.of_N (bOf (S P) s)) - KR P = Z.of_N (G2 - 4) - Z.of_N (bOf (S P) s1))%Z).
    { rewrite Erz. unfold gz. lia. }
    rewrite Enext in HC.
    specialize (IH s1 n1 (G2 - 4) (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) rr Hs1 HC).
    destruct (crossSt P s1 n1 (G2 - 4) Gs) as [[[Bs s'] n'] Ge].
    destruct IH as (Hs' & HRl & HBl & Run2).
    split; [exact Hs'|]. split; [|split].
    + cbn [map rAt]. rewrite Enext. exact HRl.
    + cbn [map trR]. rewrite Enext.
      rewrite rev_app_distr. cbn [rev app map].
      assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
        by (intros x l Hl; destruct l; [contradiction|reflexivity]).
      rewrite ERL by apply trR_ne. cbn [map]. f_equal. rewrite HBl. f_equal.
      rewrite Erz. rewrite !N2Z.inj_add, !N2Z.inj_mul. fold s1 n1 in HU. change (Z.of_N 6) with 6%Z.
      change (Z.of_N 3) with 3%Z. lia.
    + cbn [trailR]. eapply evstep_trans; [exact Run|].
      rewrite btoks_app, ls_app3. cbn [btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
      exact Run2.
Qed.
End lin3e15_inst.

Module lin3e18_inv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e18_geo.
Local Open Scope Z_scope.
Definition TrG (P h : nat) (c cr : Z) (rs : list Z) : Prop :=
  Forall (fun r => r mod mZ h = c) rs /\ Forall (RangeZ P) rs /\ Geo cr rs /\ Forall (fun r => 0 <= vv cr r) rs.
Lemma Forall_firstn {A} (Q : A -> Prop) l : forall k, Forall Q l -> Forall Q (firstn k l).
Proof.
  induction l as [|x l IH]; intros k H; [destruct k; constructor|]. destruct k as [|k]; [constructor|].
  cbn [firstn]. constructor; [exact (Forall_inv H)|apply IH; exact (Forall_inv_tail H)].
Qed.
Theorem TrG_firstn P h c cr rs k : TrG P h c cr rs -> TrG P h c cr (firstn k rs).
Proof.
  intros (H1 & H2 & H3 & H4). repeat split; [apply Forall_firstn; exact H1|apply Forall_firstn; exact H2|
    apply Geo_firstn; exact H3|apply Forall_firstn; exact H4].
Qed.
Section Next.
Variables (P h : nat) (c cr : Z).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Lemma next_range rs r' : TrG P h c cr rs ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  let l := trR (KR P) r' (map (gOut (KR P)) rs) in
  Geo cr l /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rs (removelast l) /\ 0 <= vv cr r' /\
  match rev rs with [] => True | rl :: _ => vv cr (rAt (KR P) r' (map (gOut (KR P)) rs)) = 1021 * vv cr rl end /\
  (forall k, (k <= length rs)%nat ->
     1021 ^ Z.of_nat (pred k) * vv cr r' <= 256 ^ Z.of_nat (pred k) * (255 * (AP P + 1) + cr) ->
     Forall (RangeZ P) (firstn k l) /\ Forall (fun r => 0 <= vv cr r) (firstn k l)).
Proof.
  intros (Hres & Hrng & Hgeo & Hnn) Hr Hlo l.
  assert (Hv : 0 <= vv cr r').
  { destruct rs as [|r rs0]; [exact Hr|]. pose proof (Forall_inv Hnn) as H0. cbv beta in H0. unfold vv in *. lia. }
  assert (Hr2 : match rs with [] => True | r :: _ => vv cr r' = 256 * vv cr r end).
  { destruct rs as [|r rs0]; [exact I|]. unfold vv. lia. }
  destruct (geo_next (KR P) cr rs r' Hgeo Hr2) as (G1 & G2 & G3). fold l in G1, G2.
  split; [exact G1|]. split; [exact G2|]. split; [exact Hv|]. split; [exact G3|].
  intros k Hk Hcap.
  destruct k as [|k]; [split; constructor|].
  destruct (trR_hd (KR P) (map (gOut (KR P)) rs) r') as [tl Etl]. fold l in Etl.
  assert (Hlen : length l = S (length rs)) by (unfold l; rewrite trR_length, length_map; reflexivity).
  pose proof (Geo_firstn cr l (S k) G1) as G4. rewrite Etl in G4 |- *. cbn [firstn] in G4 |- *.
  assert (Hl2 : length (firstn k tl) = k).
  { apply firstn_length_le. rewrite Etl in Hlen. cbn [length] in Hlen. lia. }
  cbn [pred] in Hcap. rewrite <- Hl2 in Hcap.
  pose proof (geo_range cr r' (firstn k tl) (Z.of_N (RloN P)) (AP P + 1) G4 Hv Hlo Hcap) as R.
  split; eapply Forall_impl; try exact R; intros x Hx; cbv beta in Hx.
  - apply RangeZ_of; [exact HP|lia|lia].
  - lia.
Qed.
Theorem e18_trail_next rs r' : TrG P h c cr rs -> r' mod mZ h = c ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  1021 ^ Z.of_nat (pred (length rs)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rs)) * (255 * (AP P + 1) + cr) ->
  let Gs := gapsOf P rs in
  let rs' := removelast (trR (KR P) r' (map gz Gs)) in
  CrossZ P r' Gs /\ TrG P h c cr rs' /\ length rs' = length rs /\
  Forall2 (fun a b => vv cr b = 256 * vv cr a) rs rs' /\
  rAt (KR P) r' (map gz Gs) mod mZ h = c /\
  match rev rs with [] => True | rl :: _ => vv cr (rAt (KR P) r' (map gz Gs)) = 1021 * vv cr rl end.
Proof.
  intros HI Hr' Haff Hlo Hcap Gs rs'.
  pose proof HI as (Hres & Hrng & Hgeo & Hnn).
  assert (EG : map gz Gs = map (gOut (KR P)) rs) by (apply gz_gapsOf; assumption).
  assert (HG : Forall (GapOK P h c) Gs) by (apply GapOK_gapsOf; assumption).
  destruct (next_range rs r' HI Haff Hlo) as (G1 & G2 & Hv & G3 & G4). cbv zeta in *.
  rewrite <- EG in G1, G2, G3, G4. fold rs' in G2.
  assert (Hlen : length (trR (KR P) r' (map gz Gs)) = S (length rs)).
  { rewrite trR_length, EG, length_map. reflexivity. }
  assert (Hlen' : length rs' = length rs) by (unfold rs'; rewrite removelast_length, Hlen; reflexivity).
  assert (Efn : rs' = firstn (length rs) (trR (KR P) r' (map gz Gs))).
  { unfold rs'. rewrite removelast_firstn_len, Hlen. reflexivity. }
  destruct (G4 (length rs) (le_n _) Hcap) as [Hrng' Hnn']. rewrite <- Efn in Hrng', Hnn'.
  assert (Hall : Forall (fun r => r mod mZ h = c) (trR (KR P) r' (map gz Gs))) by (apply res_keep; assumption).
  split; [|split; [|split; [exact Hlen'|split; [exact G2|split; [|exact G3]]]]].
  - apply (inv_cross P h c HW Gs r' Hr' HG). apply RangeAll_trR. exact Hrng'.
  - split; [exact (Forall_removelast _ _ Hall)|]. split; [exact Hrng'|]. split; [|exact Hnn'].
    apply Geo_removelast. exact G1.
  - rewrite <- trR_last. pose proof (lin3e9_inv.trR_ne (KR P) r' (map gz Gs)) as Hne.
    revert Hall Hne. generalize (trR (KR P) r' (map gz Gs)). intros l Hall Hne.
    induction l as [|x l IH]; [contradiction|]. destruct l as [|y l]; [exact (Forall_inv Hall)|].
    change (last (x :: y :: l) 0) with (last (y :: l) 0). apply IH; [exact (Forall_inv_tail Hall)|discriminate].
Qed.
Theorem e18_c2c rs s n G l0 rr : (s <= 2 * LpN (S P))%N ->
  let r' := Z.of_N G - Z.of_N (bOf (S P) s) in
  TrG P h c cr rs -> r' mod mZ h = c ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  1021 ^ Z.of_nat (pred (length rs)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rs)) * (255 * (AP P + 1) + cr) ->
  let Gs := gapsOf P rs in
  let rs' := removelast (trR (KR P) r' (map gz Gs)) in
  let '(Bs, s', n', Ge) := crossSt P s n G Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rs' /\ length rs' = length rs /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rs rs' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] = Z.of_N (6 + 3 * s + n) :: map (fun r => KR P + 6 - 3 * r) rs' /\
  (Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c /\
  match rev rs with [] => True | rl :: _ => vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl end /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Proof.
  intros Hs r' HI Hr' Haff Hlo Hcap Gs rs'.
  destruct (e18_trail_next rs r' HI Hr' Haff Hlo Hcap) as (HC & HI' & Hlen & HF & Hlast & Hfin).
  pose proof (lin3e15_inst.e9_cross P HP Gs s n G l0 rr Hs HC) as X.
  destruct (crossSt P s n G Gs) as [[[Bs s'] n'] Ge]. destruct X as (Hs' & HR & HB & Run).
  fold r' in HR, HB. split; [exact Hs'|]. split; [exact HI'|]. split; [exact Hlen|]. split; [exact HF|].
  split; [rewrite HB; unfold rs'; f_equal; apply map_ext; intro a; rewrite (KR_KU P HP); reflexivity|].
  rewrite HR. split; [exact Hlast|]. split; [exact Hfin|exact Run].
Qed.
End Next.
End lin3e18_inv.

Module lin3e18_cycle.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3m1_ucert lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_dom lin3e11_inv
 lin3e13_turn lin3e13_cycle lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv.
Section Cycle.
Variables (P h : nat) (c cr : Z).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Theorem e18_cycle13 Pb Wa rhoa na Wb rhob nb sf cE U inc lb K0 Ke W0 r0 G2 g (rz : list Z) X0 Xs :
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> (rhoa < Lp Pb)%nat ->
  ChildCertU Pb rhob (3 * rhoa + na + 2) (S P) sf cE U inc ->
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  (2 <= X0)%N -> N.to_nat (X0 - 2) = (4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + (cE + G2)))%nat ->
  map (fun X => (X - 2)%N) Xs = gapsOf P rz ->
  (N.of_nat sf <= 2 * LpN (S P))%N ->
  let r' := (Z.of_nat g - Z.of_N (bOf (S P) (N.of_nat sf)))%Z in
  TrG P h c cr rz -> (r' mod mZ h = c)%Z ->
  match rz with [] => (0 <= vv cr r')%Z | r :: _ => r' = (256 * r + cr)%Z end ->
  (Z.of_N (RloN P) <= r')%Z ->
  (1021 ^ Z.of_nat (pred (length rz)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr))%Z ->
  let Gs := gapsOf P rz in
  let rz' := removelast (trR (KR P) r' (map gz Gs)) in
  let '(Bs, s', n', Ge) := crossSt P (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rz' /\ length rz' = length rz /\ Forall2 (fun a b => vv cr b = 256 * vv cr a)%Z rz rz' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
    Z.of_N (6 + 3 * N.of_nat sf + N.of_nat (inc + (3 + nb))) :: map (fun r => KR P + 6 - 3 * r)%Z rz' /\
  ((Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c)%Z /\
  match rev rz with [] => True | rl :: _ => (vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl)%Z end /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
  cfgR (ls (ls lb K0) (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
       (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HK HW0 Ha Hb Hr HC HU Hg HX0 EX0 EXs Hsf r' HI Hr' Haff Hlo Hcap Gs rz'.
  assert (HXs : Forall (fun X => (2 <= X)%N) Xs).
  { destruct HI as (_ & Hrng & _). exact (gaps_ge2 P rz Xs HP HL Hrng EXs). }
  pose proof (e18_c2c P h c cr HP HL HW rz (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) (ls lb K0)
                ([S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0) Hsf) as X.
  cbv zeta in X. rewrite nat_N_Z in X. specialize (X HI Hr' Haff Hlo Hcap).
  fold Gs in X. fold r' in X. fold rz' in X.
  destruct (crossSt P (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) Gs) as [[[Bs s'] n'] Ge].
  destruct X as (Hs' & HI' & Hlen & HF & HB & Hres & Hfin & Run).
  split; [exact Hs'|]. split; [exact HI'|]. split; [exact Hlen|]. split; [exact HF|]. split; [exact HB|].
  split; [exact Hres|]. split; [exact Hfin|].
  rewrite !Nat2N.id in Run.
  eapply progress_evstep_trans; [|exact Run].
  apply (e13_turn Pb Wa rhoa na Wb rhob nb (S P) sf cE U inc lb K0 (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 G2 g);
    try assumption.
  - apply Forall_app. split; [exact HK|]. apply btoks_ge2. apply Forall_rev. constructor; assumption.
  - rewrite e13_trail by (try assumption; constructor; assumption).
    rewrite EX0, EXs. reflexivity.
Qed.
End Cycle.
Definition hideP (A : Prop) : Prop := A.
Section Reservoir.
Variables (P0 h : nat) (c : Z).
Variables (c1 kp kc : Z).
Variable cEc : nat.
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Local Open Scope Z_scope.
Let F := FF P0.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : 30 * cr = 22185 * (30 * F - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc cEc 0.
Hypothesis Hres : (cr + 255 * c) mod mZ h = 0.
Hypothesis HU0 : 0 <= U16 P0.
Theorem e18_cycle Wa rhoa na Wb rhob nb ct sf inc lb K0 Ke W0 r0 (rz : list Z) X0 Xs xm x0 :
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  Z.of_nat rhoa = 256 * x0 + 17 * c1 -> x0 = 256 * xm + 17 * c1 ->
  lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (S P, sf, 4%nat, inc, cEc) ->
  (sf <= 2 * LpN (S P))%N ->
  (2 <= X0)%N -> map (fun X => (X - 2)%N) Xs = gapsOf P rz -> rz <> [] ->
  TrG P h c cr rz -> 30 * hd 0 rz = R30 P0 c1 kp kc cEc xm -> 30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0 ->
  Z.of_N (RloN P) <= cr + hd 0 rz ->
  let gz := Z.of_N X0 - 2 - 4 - Z.of_nat (usedF (FE Pb tE) rhoa rhoa) - Z.of_nat (cOv Pb) - Z.of_nat cEc - U16 P0 in
  let r' := gz - Z.of_N (bOf (S P) sf) in
  1021 ^ Z.of_nat (pred (length rz)) * (255 * (256 * hd 0 rz + cr) + cr)
    <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr) ->
  let g := Z.to_nat gz in
  let n0 := (N.to_nat inc + (3 + nb))%nat in
  let Gs := gapsOf P rz in
  let rz' := removelast (trR (KR P) r' (map lin3e9_inv.gz Gs)) in
  r' = 256 * hd 0 rz + cr /\ r' mod mZ h = c /\ hd 0 rz' = r' /\ 30 * r' = R30 P0 c1 kp kc cEc x0 /\
  30 * (Z.of_N (6 + 3 * sf + N.of_nat n0) - 6) = L30 P0 c1 kp kc (Z.of_nat rhoa) /\
  let '(Bs, s', n', Ge) := crossSt P sf (N.of_nat n0) (N.of_nat g) Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rz' /\ length rz' = length rz /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rz rz' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
    Z.of_N (6 + 3 * sf + N.of_nat n0) :: map (fun r => KR P + 6 - 3 * r)%Z rz' /\
  ((Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c)%Z /\
  match rev rz with [] => True | rl :: _ => vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl end /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
  cfgR (ls (ls lb K0) (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
       (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HK HW0 Ca Cb Hrb Hx0 Hxm HC Hsf HX0 EXs Hne HI Hr30 HX30 Hlo gz r' Hcap g n0 Gs rz'.
  apply (fun x : hideP _ => x) in Hcap.
  destruct (arrival30 P0 c1 kp kc cEc Wa rhoa na Wb rhob nb ct (S P) sf inc Ca Cb Hrb HC Hsf) as (_ & EO & EL).
  pose proof Ca as (Ha & Hra & Hna & Hca). pose proof Cb as (Hb & Hrb' & Hnb & Hcb).
  pose proof (r0_30 P0 c1 kp kc cEc x0 rhoa sf (Z.of_N X0) gz Hx0 Hra Hca HX30 EO Hsf eq_refl) as ER. fold r' in ER.
  assert (Er : r' = 256 * hd 0 rz + cr).
  { change (30 * r' = R30 P0 c1 kp kc cEc x0) in ER. rewrite (R30_aff P0 c1 kp kc cEc x0), Hxm in ER. rewrite (R30_aff P0 c1 kp kc cEc xm) in Hr30. fold F in ER, Hr30.
    clearbody r'. clear - ER Hr30 Hcr. revert ER Hr30 Hcr. generalize (R30 P0 c1 kp kc cEc 0) (hd 0 rz) F.
    intros R0 r0 f ER Hr30 Hcr. lia. }
  destruct rz as [|rh rz0] eqn:Erz; [congruence|]. cbn [hd] in *.
  pose proof HI as (Hres0 & Hrng0 & _ & _).
  assert (Hr0 : 0 <= rh) by (apply Forall_inv in Hrng0; destruct Hrng0 as [H1 _]; (clear - H1 Hres P; lia)).
  assert (HL1 : r' mod mZ h = c).
  { rewrite Er. apply aff_res; [apply mZ_pos| |exact Hres]. apply Forall_inv in Hres0. exact Hres0. }
  assert (Hr'lo : Z.of_N (RloN P) <= r') by (clear - Er F HL1 Hcr Hlo Hna Hnb Hr0 Hrb Hres Hx0 Hxm P gz r'; lia).
  assert (Hgz : 0 <= gz) by (unfold r' in Hr'lo; (clear - Er F HL1 Hcr Hlo Hna Hnb Hr'lo Hr0 Hrb Hres Hx0 Hxm P gz r'; lia)).
  split; [exact Er|]. split; [exact HL1|].
  assert (Hhd : hd 0 rz' = r').
  { unfold rz', Gs. cbn [gapsOf map trR].
    destruct (trR_hd (KR P) (map lin3e9_inv.gz (map (fun r1 => Z.to_N (KR P + 4 - 3 * r1)) rz0))
                (lin3e9_inv.gz (Z.to_N (KR P + 4 - 3 * rh)) + 4 * r' - KR P)) as [tl Etl].
    rewrite Etl. reflexivity. }
  split; [exact Hhd|]. split; [exact ER|].
  split.
  { unfold n0. rewrite <- EL. lia. }
  pose proof (lin3m3_child.childChk_cert _ _ _ _ _ _ _ _ _ HC) as Cert. rewrite !Nat2N.id in Cert.
  change (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat 4) with (U16 P0) in Cert.
  pose proof (e18_cycle13 P h c cr ltac:(unfold P; (clear - P Pb gz r'; lia)) HL HW Pb Wa rhoa na Wb rhob nb (N.to_nat sf) cEc (U16 P0)
                (N.to_nat inc) lb K0 Ke W0 r0 (Z.to_nat (gz + U16 P0)) g (rh :: rz0) X0 Xs HK HW0 Ha Hb Hra Cert
                ltac:((clear - Hr'lo P gz r'; lia)) ltac:(unfold g; (clear - HU0 Hr'lo P gz r'; lia)) HX0
                ltac:(unfold gz in *; (clear - HU0 Hr'lo P Pb gz r'; lia)) EXs ltac:(rewrite N2Nat.id; exact Hsf)) as X.
  cbv zeta in X. rewrite N2Nat.id in X.
  assert (Eg : Z.of_nat g = gz) by (unfold g; apply Z2Nat.id; exact Hgz). rewrite Eg in X.
  fold r' in X. unfold hideP in Hcap. rewrite <- Er in Hcap.
  specialize (X HI HL1 Er Hr'lo Hcap).
  fold n0 in X. fold Gs in X. fold rz' in X.
  destruct (crossSt P sf (N.of_nat n0) (N.of_nat g) Gs) as [[[Bs s'] n'] Ge].
  exact X.
Qed.
End Reservoir.
End lin3e18_cycle.
