From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_ddj lin3e29_stop.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_word lin3e49_vc lin3e48_abse lin3e15_cross lin3e9_unit lin3e77_end.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
