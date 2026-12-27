(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi
 d40_to_r20_jumpc e12_to_e17_bval e17_to_e19_step e22_to_e55_even e29_to_e55_aoff e48_to_e88_norm e50_to_e87_run e67_to_e72_word m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e49_vc.
Import lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3r13_psi lin3e9_unit lin3e15_psi.
Local Open Scope N_scope.
Definition mkp2 (a b : nat) : option ps :=
  match a, b with
  | 1%nat, 0%nat => Some lin3k_phi.pA | 1%nat, 1%nat => Some pB | 1%nat, 2%nat => Some pBp
  | 0%nat, 0%nat => Some pC | 0%nat, 1%nat => Some pD | 0%nat, 2%nat => Some pDp
  | _, _ => None
  end.
Lemma mkp2_dg a b x : mkp2 a b = Some x -> pdig x = [a; b].
Proof.
  destruct a as [|[|a]]; destruct b as [|[|[|b]]]; cbn [mkp2]; intro H; inversion H; reflexivity.
Qed.
Fixpoint prs (D : list nat) : option (list ps) :=
  match D with
  | [] => Some []
  | a :: D1 => match D1 with
               | b :: D' => match mkp2 a b, prs D' with Some x, Some W => Some (x :: W) | _, _ => None end
               | [] => None
               end
  end.
Lemma prs_dg_aux n : forall D W, (length D <= n)%nat -> prs D = Some W -> dg W = D.
Proof.
  induction n as [|n IH]; intros D W HL H.
  - destruct D; [|cbn in HL; lia]. cbn in H. injection H as <-. reflexivity.
  - destruct D as [|a [|b D']]; cbn [prs] in H; try discriminate.
    + injection H as <-. reflexivity.
    + destruct (mkp2 a b) as [x|] eqn:E; [|discriminate]. destruct (prs D') as [W'|] eqn:E'; [|discriminate].
      injection H as <-. cbn [dg]. rewrite (mkp2_dg _ _ _ E), (IH D' W' ltac:(cbn [length] in HL; lia) E'). reflexivity.
Qed.
Lemma prs_dg D W : prs D = Some W -> dg W = D.
Proof. exact (prs_dg_aux (length D) D W (le_n _)). Qed.
End lin3e49_vc.

Module lin3e77_end.
Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3d38_level0 lin3d31_child lin3e13_turn lin3e15_psi lin3e17_word
 lin3e23_body lin3e49_vc lin3e48_abse lin3e49_te lin3e15_cross lin3e9_unit lin3e50_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma stk_spec X : stk (1 :: X ++ [0; 0]) = [2; 2] ++ stk X ++ [3].
Proof.
  unfold stk. rewrite map_cons, map_app. cbn [rev]. rewrite rev_app_distr. reflexivity.
Qed.
Lemma spec_toks s K' X : stk X = s :: K' -> lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) = stk (1 :: X ++ [0; 0]).
Proof. intro H. rewrite stk_spec, H. reflexivity. Qed.
Lemma stk_ge2 D : Forall (le 2) (stk D).
Proof.
  unfold stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
  destruct Hx as (y & <- & _). lia.
Qed.
Theorem toks_walk l n D Ktop W0 r : Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true -> D <> [] ->
  lin3w_wipe.CHr (ls l (stk D ++ [0; n])) Ktop W0 r -[tm]->* cfgR l n (enc (inc_head D)) (rs (tl0 (lin3w_episodes.fw Ktop W0)) r).
Proof.
  intros HK HW HD.
  assert (E : lin3w_wipe.CHr (ls l (stk D ++ [0; n])) Ktop W0 r = lin3w_wipe.CHr (lin3r_round.base l n) (Ktop ++ stk D) W0 r).
  { unfold lin3w_wipe.CHr. rewrite lin3s3_ret.ls_app3. rewrite (lin3s3_ret.ls_app3 (lin3r_round.base l n)). reflexivity. }
  rewrite E.
  eapply evstep_trans; [apply lin3w_wipe.walk2_sound; exact HW|].
  rewrite lin3s3_walk.walk2_all by (apply Forall_app; split; [exact HK | apply stk_ge2]).
  cbn [fst snd]. rewrite lin3d0_closure.fw_app.
  assert (EF : lin3w_episodes.fw (stk D) (lin3w_episodes.fw Ktop W0) = enc (inc_head D) ++ tl0 (lin3w_episodes.fw Ktop W0)).
  { apply lin3d0_closure.fw_walk. apply walk_stk; [exact HD|].
    apply startsPO'_nz. apply lin3d38_level0.startsPO'_fw. exact HW. }
  rewrite EF. unfold cfgR, CHr, lin3w_wipe.CHr. rewrite rs_app. apply evstep_refl.
Qed.
Local Open Scope N_scope.
Definition specSt (PE : nat) (wJ : list ps) (cnt : N) : option (rst * N) :=
  match dg wJ with
  | d1 :: D' =>
    match prs (D' ++ [0%nat]) with
    | Some Zz =>
      match normG 6 Zz 0 0 with
      | Some (Zf, j, k) =>
        match okGS Zf with
        | Some (lz, sl) =>
          if (Nat.leb d1 1 && Nat.eqb (length Zf) PE)%bool
          then Some ((FO PE tE, stOf PE (Nat.eqb d1 0) (lz - sl - 1), cnt + 3 * j), 4 * k) else None
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | [] => None
  end.
Theorem specSt_ok PE wJ cnt st c l r : specSt PE wJ cnt = Some (st, c) ->
  cfgR l (N.to_nat cnt) (enc (2 :: dg wJ ++ [0; 0])%nat) ([S0]^^(N.to_nat c) *> r) -[tm]->* rden st l r.
Proof.
  unfold specSt. destruct (dg wJ) as [|d1 D'] eqn:ED; [discriminate|].
  destruct (prs (D' ++ [0%nat])) as [Zz|] eqn:EP; [|discriminate].
  destruct (normG 6 Zz 0 0) as [[[Zf j] k]|] eqn:EN; [|discriminate].
  destruct (okGS Zf) as [[lz sl]|] eqn:EK; [|discriminate].
  destruct (Nat.leb d1 1 && Nat.eqb (length Zf) PE)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [H1 H2]. apply Nat.leb_le in H1. apply Nat.eqb_eq in H2.
  intro E. injection E as <- <-.
  pose proof (prs_dg _ _ EP) as EDg.
  destruct (normG_val _ _ _ _ _ _ _ EN) as (HokZ & I1 & LZ & _).
  destruct (okGS_ok Zf lz sl EK) as (_ & _ & El & Ei).
  set (hb := Nat.eqb d1 0).
  assert (Ehd : hdd hb = d1). { unfold hb, hdd. destruct d1 as [|[|d1]]; cbn; lia. }
  destruct (reg_phi PE hb Zf HokZ H2 I1) as [E1 _].
  replace (lz - sl - 1) with (idx Zf) by lia.
  unfold rden.
  change (fst (phiFN (FO PE tE) (stOf PE hb (idx Zf)))) with (fst (phiFN (FO PE t1) (stOf PE hb (idx Zf)))).
  rewrite E1.
  change (snd (phiFN (FO PE tE) (stOf PE hb (idx Zf)))) with tE.
  assert (HU : Forall (fun x => (x <= 1)%nat) [d1]) by (constructor; [exact H1 | constructor]).
  pose proof (normG_runT [d1] HU 6 Zz 0 0 Zf j k l (N.to_nat cnt) r EN) as R.
  unfold rg in R. rewrite EDg in R.
  replace ((2 :: [d1]) ++ (D' ++ [0]) ++ [0])%nat with (2 :: (d1 :: D') ++ [0; 0])%nat in R
    by (cbn [app]; rewrite <- app_assoc; reflexivity).
  cbn [tc Str_app] in R.
  replace (4 * N.to_nat (k - 0))%nat with (N.to_nat (4 * k)) in R by lia.
  replace (3 * N.to_nat (j - 0) + N.to_nat cnt)%nat with (N.to_nat (cnt + 3 * j)) in R by lia.
  unfold reg. rewrite Ehd. cbn [tc Str_app]. exact R.
Qed.
Lemma specSt_fam PE wJ cnt st c : specSt PE wJ cnt = Some (st, c) -> exists s n, st = (FO PE tE, s, n) /\ dg wJ <> [].
Proof.
  unfold specSt. destruct (dg wJ) as [|d1 D']; [discriminate|].
  destruct (prs (D' ++ [0%nat])) as [Zz|]; [|discriminate].
  destruct (normG 6 Zz 0 0) as [[[Zf j] k]|]; [|discriminate].
  destruct (okGS Zf) as [[lz sl]|]; [|discriminate].
  destruct (Nat.leb d1 1 && Nat.eqb (length Zf) PE)%bool; [|discriminate].
  intro E. injection E as <- <-. eexists _, _. split; [reflexivity | discriminate].
Qed.
Local Open Scope nat_scope.
Theorem end_turn Pb Wa rhoa na PE wJ s K' cnt st c l Ktop W0 r0 g Z :
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rhoa < Lp Pb ->
  stk (dg wJ) = s :: K' -> specSt PE wJ cnt = Some (st, c) -> N.to_nat c <= 3 * rhoa + na + 6 ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^(4 + (usedF (FE Pb tE) rhoa rhoa + lin3m2_ahalf.cOv Pb + g)) *> Z ->
  lin3w_wipe.CHr (resL (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) ++ [0; N.to_nat cnt])) na Wa) Ktop W0 r0 -[tm]->+
  rden st l ([S0]^^(3 * rhoa + na + 6 - N.to_nat c) *> lin3m2_ahalf.WOv Pb *> [S0]^^g *> Z).
Proof.
  intros HK HW Ha Hr Hs HS Hc HZ.
  set (LL := ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3]) ++ [0; N.to_nat cnt])).
  eapply evstep_progress_trans; [apply chunk_walk; assumption|].
  rewrite HZ, zeros_split.
  eapply progress_trans; [exact (chunk_round Pb Wa rhoa _ na _ Ha)|].
  pose proof (lin3m2_ahalf.bc_ovf_x Pb rhoa LL [] (3 + na) g Z Hr) as R3. cbn [tc Str_app ls] in R3.
  eapply progress_evstep_trans; [exact R3|].
  destruct (specSt_fam _ _ _ _ _ HS) as (_ & _ & _ & HD).
  assert (ELL : LL = ls l (stk (1 :: dg wJ ++ [0; 0]) ++ [0; N.to_nat cnt])).
  { unfold LL. rewrite app_assoc, (spec_toks s K' (dg wJ) Hs). reflexivity. }
  rewrite ELL.
  pose proof (toks_walk l (N.to_nat cnt) (1 :: dg wJ ++ [0; 0]) [] (repeat Tp (S (3 + (3 * rhoa + (3 + na)))))
                (lin3m2_ahalf.WOv Pb *> [S0]^^g *> Z) (Forall_nil _) eq_refl ltac:(discriminate)) as R4.
  change (lin3w_episodes.fw [] ?x) with x in R4. rewrite rs_tl0_rep in R4. cbn [inc_head] in R4.
  eapply evstep_trans; [exact R4|].
  replace (3 + (3 * rhoa + (3 + na))) with (N.to_nat c + (3 * rhoa + na + 6 - N.to_nat c)) by lia.
  rewrite zeros_split.
  exact (specSt_ok PE wJ cnt st c l _ HS).
Qed.
End lin3e77_end.

Module lin3e95_spec.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_ddj lin3e29_stop lin3e72_word lin3e49_vc lin3e48_abse
 lin3e15_cross lin3e9_unit lin3e77_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma prs_dgW w : prs (dg w) = Some w.
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [dg]. destruct x; cbn [pdig app prs lin3e49_vc.mkp2]; rewrite IH; reflexivity. Qed.
Definition shz (x0 : ps) (W : list ps) : list ps := shp (plo x0) W ++ [lin3e17_ddj.mkp (lastlo (plo x0) W) 0].
Lemma plo_le1 x : nfz x = true -> plo x <= 1.
Proof. destruct x; cbn; intro H; try discriminate; lia. Qed.
Lemma shz_dg x0 W : NF (x0 :: W) -> dg (x0 :: W) ++ [0] = phi_ x0 :: dg (shz x0 W).
Proof.
  intro H. inversion H as [|? ? Hx HW]; subst. unfold shz. rewrite dg_app. cbn [dg]. rewrite app_nil_r.
  pose proof (shp_dg W (plo x0) (plo_le1 x0 Hx) HW) as E.
  pose proof (lastlo_le W (plo x0) (plo_le1 x0 Hx) HW) as Hl.
  assert (Ep : pdig x0 = [phi_ x0; plo x0]) by (destruct x0; cbn in Hx; try discriminate; reflexivity).
  rewrite Ep. cbn [app]. f_equal.
  assert (Em : pdig (lin3e17_ddj.mkp (lastlo (plo x0) W) 0) = [lastlo (plo x0) W; 0]).
  { destruct (lastlo (plo x0) W) as [|[|z]]; try lia; reflexivity. }
  rewrite Em. change (plo x0 :: dg W ++ [0]) with ((plo x0 :: dg W) ++ [0]). rewrite E, <- app_assoc. reflexivity.
Qed.
Local Open Scope N_scope.
Lemma shp_Tv W : forall d, (d <= 1)%nat -> NF W ->
  Tv (shp d W ++ [lin3e17_ddj.mkp (lastlo d W) 0%nat]) + 2 * Tv W + 4 = (2 * N.of_nat d + 2) * 4 ^ N.of_nat (S (length W)).
Proof.
  induction W as [|x W IH]; intros d Hd HW.
  - destruct d as [|[|d]]; try lia; reflexivity.
  - inversion HW as [|? ? Hx HW']; subst. specialize (IH (plo x) (plo_le1 x Hx) HW').
    cbn [shp lastlo app Tv length]. rewrite length_app, shp_length. cbn [length].
    replace (length W + 1)%nat with (S (length W)) by lia.
    rewrite !Nat2N.inj_succ, !N.pow_succ_r' in *. set (q := 4 ^ N.of_nat (length W)) in *.
    destruct x; cbn in Hx; try discriminate; destruct d as [|[|d]]; try lia; cbn [phi_ plo lin3e17_ddj.mkp tdg N.of_nat] in *; lia.
Qed.
Lemma shp_cells W : forall d, (d <= 1)%nat -> NF W ->
  lin3s7_blk.cellsW (shp d W ++ [lin3e17_ddj.mkp (lastlo d W) 0%nat]) = N.of_nat d + lin3s7_blk.cellsW W.
Proof.
  induction W as [|x W IH]; intros d Hd HW.
  - destruct d as [|[|d]]; try lia; reflexivity.
  - inversion HW as [|? ? Hx HW']; subst. specialize (IH (plo x) (plo_le1 x Hx) HW').
    cbn [shp lastlo app lin3s7_blk.cellsW]. rewrite IH.
    destruct x; cbn in Hx; try discriminate; destruct d as [|[|d]]; try lia; cbn [phi_ plo lin3e17_ddj.mkp ccl N.of_nat]; lia.
Qed.
Lemma rndc_NF_A u : NF u -> rndc true (u ++ [pA]) = (u ++ [pB], false, true).
Proof.
  induction 1 as [|x u Hx _ IH]; [reflexivity|].
  cbn [app]. destruct x; cbn in Hx; try discriminate; cbn [rndc]; rewrite IH; reflexivity.
Qed.
Lemma okGS_snocA u : okGS (u ++ [pA]) = None.
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [app okGS]. rewrite IH. destruct x; reflexivity. Qed.
Lemma okGS_len w l sl : okGS w = Some (l, sl) -> l = LpN (length w).
Proof. intro H. destruct (okGS_ok w l sl H) as (_ & _ & E & _). exact E. Qed.
Lemma okGS_NFapp u : NF u -> forall v l sl, okGS v = Some (l, sl) -> N.of_nat (length u) <= sl ->
  exists sl', okGS (u ++ v) = Some (LpN (length (u ++ v)), sl') /\ sl <= sl' + N.of_nat (length u).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v l sl Hv Hs.
  - exists sl. cbn [app length]. rewrite Hv, (okGS_len v l sl Hv). split; [reflexivity|lia].
  - cbn [length] in Hs. destruct (IH v l sl Hv ltac:(lia)) as (s1 & E1 & B1).
    cbn [app okGS length]. rewrite E1. rewrite LpN_S. set (L := LpN (length (u ++ v))) in *. pose proof (LpN_pos (length (u ++ v))) as HL. fold L in HL.
    destruct x; cbn in Hx; try discriminate; cbn [okG1].
    + assert (E : (1 <=? s1) = true) by (apply N.leb_le; lia). rewrite E. eexists. split; [reflexivity|lia].
    + eexists. split; [reflexivity|lia].
    + eexists. split; [reflexivity|lia].
    + eexists. split; [reflexivity|lia].
Qed.
Lemma valW_NF_pos w : NF w -> w <> [] -> 1 <= valW w.
Proof.
  intros H Hn. destruct w as [|x v]; [congruence|]. inversion H as [|? ? Hx _]; subst. cbn [valW].
  destruct x; cbn in Hx; try discriminate; cbn [offp]; lia.
Qed.
Lemma okI_NF w l sl : okGS w = Some (l, sl) -> NF w -> w <> [] -> okI w = true /\ idx w = l - sl - 1 /\ 1 <= idx w /\ okG w.
Proof.
  intros H Hn Hw. destruct (okGS_ok w l sl H) as (Hok & _ & _ & Es).
  assert (H1 : 1 <= idx w). { unfold idx. rewrite (lin3e29_stop.fex_NF w Hn). pose proof (valW_NF_pos w Hn Hw). lia. }
  unfold okI. rewrite H. split; [apply N.leb_le; lia|]. split; [lia|]. split; assumption.
Qed.
Theorem spec_gen PE x0 W cnt U V l sl :
  NF (x0 :: W) -> S (length W) = PE -> lastlo (plo x0) W = 1%nat ->
  shp (plo x0) W = U ++ V -> okGS (V ++ [pB]) = Some (l, sl) -> N.of_nat (length U) <= sl ->
  let Zf := shp (plo x0) W ++ [pB] in
  specSt PE (x0 :: W) cnt = Some ((FO PE tE, stOf PE (Nat.eqb (phi_ x0) 0) (idx Zf), cnt + 3), 4) /\
  okG Zf /\ 1 <= idx Zf /\ length Zf = PE /\ NF Zf /\
  (Ev Zf + 2 * Z.of_N (Tv (x0 :: W)) + 8 = (1 + Z.of_nat (phi_ x0)) * 4 ^ Z.of_nat (S PE))%Z /\
  lin3s7_blk.cellsW Zf + N.of_nat (phi_ x0) = lin3s7_blk.cellsW (x0 :: W) + 1.
Proof.
  intros HN HL Hlast Hsp HV HU Zf.
  inversion HN as [|? ? Hx HW]; subst x l0.
  assert (HNs : NF (shp (plo x0) W)) by apply shp_NF.
  assert (HNZ : NF Zf) by (unfold Zf; apply NF_app; split; [exact HNs | repeat constructor]).
  assert (HNU : NF U) by (rewrite Hsp in HNs; apply NF_app in HNs; tauto).
  destruct (okGS_NFapp U HNU (V ++ [pB]) l sl HV HU) as (sl' & EZ & _).
  rewrite app_assoc, <- Hsp in EZ. fold Zf in EZ.
  assert (Hne : Zf <> []) by (unfold Zf; destruct (shp (plo x0) W); discriminate).
  destruct (okI_NF Zf _ _ EZ HNZ Hne) as (HI & Ei & H1 & Hok).
  assert (LZ : length Zf = PE) by (unfold Zf; rewrite length_app, shp_length; cbn [length]; lia).
  assert (Esz : shz x0 W = shp (plo x0) W ++ [pA]) by (unfold shz; rewrite Hlast; reflexivity).
  split; [|split; [exact Hok|split; [exact H1|split; [exact LZ|split; [exact HNZ|split]]]]].
  - unfold specSt.
    assert (Ed : dg (x0 :: W) = phi_ x0 :: (plo x0 :: dg W)).
    { cbn [dg]. destruct x0; cbn in Hx; try discriminate; reflexivity. }
    rewrite Ed.
    assert (Ep : (plo x0 :: dg W) ++ [0%nat] = dg (shz x0 W)).
    { pose proof (shz_dg x0 W HN) as E. rewrite Ed in E. cbn [app] in E. injection E as E. exact E. }
    rewrite Ep, prs_dgW, Esz.
    change (normG 6 (shp (plo x0) W ++ [pA]) 0 0) with
      (if okI (shp (plo x0) W ++ [pA]) then Some (shp (plo x0) W ++ [pA], 0, 0) else
         match rnd (shp (plo x0) W ++ [pA]) with (Z', false, e) => normG 5 Z' (0 + 1) (if e then 0 + 1 else 0) | _ => None end).
    unfold okI at 1. rewrite okGS_snocA. unfold rnd. rewrite (rndc_NF_A _ HNs). fold Zf.
    change (normG 5 Zf (0 + 1) (0 + 1)) with (if okI Zf then Some (Zf, 0 + 1, 0 + 1) else
         match rnd Zf with (Z', false, e) => normG 4 Z' (0 + 1 + 1) (if e then 0 + 1 + 1 else 0 + 1) | _ => None end).
    rewrite HI, EZ.
    assert (Eb : (Nat.leb (phi_ x0) 1 && Nat.eqb (length Zf) PE)%bool = true).
    { rewrite LZ, Nat.eqb_refl. destruct x0; reflexivity. }
    rewrite Eb, <- Ei. reflexivity.
  - pose proof (shp_Tv W (plo x0) (plo_le1 x0 Hx) HW) as ET. rewrite Hlast in ET.
    assert (EN : Tv Zf + 2 * Tv (x0 :: W) + 8 = (1 + N.of_nat (phi_ x0)) * 4 ^ N.of_nat (S PE)).
    { unfold Zf. rewrite Tv_app in ET |- *. cbn [length Tv tdg lin3e17_ddj.mkp] in ET |- *. change (4 ^ N.of_nat 1) with 4 in *.
      rewrite <- HL. rewrite (Nat2N.inj_succ (S (length W))), N.pow_succ_r'. set (Q := 4 ^ N.of_nat (S (length W))) in *.
      set (T1 := Tv (shp (plo x0) W)) in *. set (T2 := Tv W) in *.
      destruct x0; cbn in Hx; try discriminate; cbn [phi_ plo tdg N.of_nat] in *; lia. }
    rewrite (lin3e17_abs.Ev_NF Zf HNZ), <- lin3e72_word.p4_NZ.
    destruct x0; cbn in Hx; try discriminate; cbn [phi_ N.of_nat Z.of_nat] in *; lia.
  - pose proof (shp_cells W (plo x0) (plo_le1 x0 Hx) HW) as EC. rewrite Hlast in EC.
    unfold Zf. rewrite cellsW_app in *. cbn [lin3s7_blk.cellsW ccl lin3e17_ddj.mkp] in *.
    destruct x0; cbn in Hx; try discriminate; cbn [phi_ plo ccl N.of_nat] in *; lia.
Qed.
End lin3e95_spec.
