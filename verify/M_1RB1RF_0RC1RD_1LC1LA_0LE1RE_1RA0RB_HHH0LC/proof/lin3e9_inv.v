From L3 Require Import b2_to_r6_sym c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e8_arith lin3e9_unit.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_ret lin3s3_fdesc lin3r20_round lin3r20_jumpc lin3s7_blk lin3r13_psi
 lin3e8_arith lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope N_scope.
Definition kap (P : nat) : N := cellsW (blkN P (LpN P - 3)).
Lemma uE_zero q : usedEndF q t1 = 0%nat.
Proof.
  rewrite usedEndF_eq. unfold usedEnd, cdiff. cbn [phiF endF fst snd phiO Nat.eqb].
  rewrite !rl_enc. cbn [dsum length]. lia.
Qed.
Lemma cellsO P s : cellsFN (FO P t1) s = (rl (enc (phiO P (N.to_nat s))) + 1)%nat.
Proof. unfold cellsFN. destruct (phiFN_O P s) as [-> ->]. reflexivity. Qed.
Lemma cQ_cells P : (1 <= P)%nat ->
  (cellsFN (FO P t1) (scN P + 1) + cQ (S P) = cellsFN (FO P t1) (scN P) + 3)%nat.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5. pose proof (LpN_eq P) as EL. pose proof (Lp_pos P) as Hp.
  unfold cQ. replace (S P - 1)%nat with P by lia.
  assert (EX : phiOF P (2 * lin3e0_fastphi.LpF P - 1) = phiO P (2 * Lp P - 1)).
  { rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp P) - 1)%N with (N.of_nat (2 * Lp P - 1)) by lia. apply phiOF_eq. }
  rewrite EX.
  destruct (conjO P (2 * Lp P - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc]. rewrite Hc.
  apply roundT_cells in Hc. rewrite !cellsO.
  replace (N.to_nat (scN P + 1)) with (2 * Lp P - 1)%nat by (unfold scN; lia).
  replace (N.to_nat (scN P)) with (2 * Lp P - 1 - 1)%nat by (unfold scN; lia).
  cbn [tlen tc length] in Hc. lia.
Qed.
Lemma cells_sc P : (1 <= P)%nat -> N.of_nat (cellsFN (FO P t1) (scN P)) = 12 + 6 * N.of_nat P + kap P.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO P t1) (scN P) (or_intror eq_refl)) by (unfold scN; cbn [maxSN]; lia).
  unfold hdF, rrF, gB, kap, scN. cbn [isOdd levF baseF tlen tc length].
  destruct (N.eqb_spec (2 * LpN P - 2) 0); [lia|]. destruct (N.leb_spec (2 * LpN P - 2) (LpN P)); [lia|].
  replace (2 * LpN P - 2 - LpN P - 1) with (LpN P - 3) by lia. lia.
Qed.
Lemma cells_sc1 P : (1 <= P)%nat ->
  N.of_nat (cellsFN (FO P t1) (scN P + 1)) = 12 + 6 * N.of_nat P + cellsW (blkN P (LpN P - 2)).
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO P t1) (scN P + 1) (or_intror eq_refl)) by (unfold scN; cbn [maxSN]; lia).
  unfold hdF, rrF, gB, scN. cbn [isOdd levF baseF tlen tc length].
  destruct (N.eqb_spec (2 * LpN P - 2 + 1) 0); [lia|]. destruct (N.leb_spec (2 * LpN P - 2 + 1) (LpN P)); [lia|].
  replace (2 * LpN P - 2 + 1 - LpN P - 1) with (LpN P - 2) by lia. lia.
Qed.
Lemma cells_0 P : (1 <= P)%nat ->
  N.of_nat (cellsFN (FO (S P) t1) 0) = 21 + 6 * N.of_nat P + cellsW (blkN P (LpN P - 2)).
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO (S P) t1) 0 (or_intror eq_refl)) by (cbn [maxSN]; lia).
  unfold hdF, rrF, gB. cbn [isOdd levF baseF tlen tc length N.eqb].
  rewrite LpN_S. cbn [blkN].
  destruct (N.eqb_spec (4 * LpN P + 1 - 1) 0); [lia|]. destruct (N.leb_spec (4 * LpN P + 1 - 1) (LpN P)); [lia|].
  destruct (N.leb_spec (4 * LpN P + 1 - 1) (2 * LpN P)); [lia|].
  destruct (N.eqb_spec (4 * LpN P + 1 - 1) (2 * LpN P + 1)); [lia|].
  destruct (N.leb_spec (4 * LpN P + 1 - 1) (3 * LpN P + 1)); [lia|].
  replace (4 * LpN P + 1 - 1 - 3 * LpN P - 2) with (LpN P - 2) by lia. cbn [cellsW ccl]. lia.
Qed.
Lemma Kc1 P : Kc (FO P t1) 1 = (- 10 - 4 * Z.of_nat P)%Z.
Proof. unfold Kc, offR. cbn [isOdd levF baseF tlen tc length N.eqb Pos.eqb]. lia. Qed.
Lemma AP_closed P : (1 <= P)%nat ->
  AP P = (6 * Z.of_N (LpN P) - 8 - 2 * Z.of_nat P - Z.of_N (kap P))%Z.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5. pose proof (cells_sc P HP) as E.
  unfold AP, psiC, psi. rewrite Kc1. apply (f_equal Z.of_N) in E. rewrite nat_N_Z in E.
  rewrite E. unfold scN. lia.
Qed.
Theorem KU_closed P : (1 <= P)%nat ->
  KU P = (24 * Z.of_N (LpN P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kap P))%Z.
Proof. intro HP. pose proof (LpN_ge5 P HP) as H5. unfold KU. rewrite (AP_closed P HP). unfold scN. lia. Qed.
Theorem KR_KU P : (1 <= P)%nat -> KR P = KU P.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  pose proof (cQ_cells P HP) as E1. pose proof (cells_sc1 P HP) as E2. pose proof (cells_0 P HP) as E3.
  pose proof (cells_sc P HP) as E4.
  unfold KR, KU. rewrite uE_zero, (Kc1 (S P)), (AP_closed P HP). unfold psi, scN. lia.
Qed.
Lemma lastP_nil_inv w : lastP w = pB \/ lastP w = pD -> w <> [].
Proof. intros H E. subst w. cbn in H. destruct H; discriminate. Qed.
Lemma okS_ext u : NF u -> forall v l sl, okS v = Some (l, sl) -> N.of_nat (length u) <= sl ->
  exists l' sl', okS (u ++ v) = Some (l', sl') /\ sl <= sl' + N.of_nat (length u).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v l sl Hv Hlen.
  - exists l, sl. split; [exact Hv|]. cbn. lia.
  - cbn [length] in Hlen. destruct (IH v l sl Hv ltac:(lia)) as (l' & sl' & E & Hs).
    destruct (okS_ok _ _ _ E) as (_ & El & _). pose proof (LpN_pos (length (u ++ v))) as Hp. rewrite <- El in Hp.
    cbn [app]. rewrite okS_cons, E. cbn [okS1 length].
    destruct x; cbn in Hx; try discriminate.
    + destruct (N.leb_spec 1 sl'); [|lia]. eexists _, _. split; [reflexivity|]. lia.
    + eexists _, _. split; [reflexivity|]. lia.
    + eexists _, _. split; [reflexivity|]. lia.
    + eexists _, _. split; [reflexivity|]. lia.
Qed.
Lemma okS_ext_okW u v l sl : NF u -> okS v = Some (l, sl) -> N.of_nat (length u) <= sl -> okW (u ++ v).
Proof.
  intros Hu Hv Hl. destruct (okS_ext u Hu v l sl Hv Hl) as (l' & sl' & E & _). exact (proj1 (okS_ok _ _ _ E)).
Qed.
Lemma lowW_app T a : forall h, lowW T (a + h) = lowW (T / 4 ^ N.of_nat h) a ++ lowW T h.
Proof.
  induction a as [|a IH]; intro h; [reflexivity|].
  cbn [Nat.add lowW app]. rewrite IH. f_equal. f_equal.
  rewrite N.Div0.div_div. f_equal. f_equal.
  rewrite <- N.pow_add_r. f_equal. lia.
Qed.
Definition mZ (h : nat) : Z := (4 ^ Z.of_nat (S h))%Z.
Definition Wok (P h : nat) (c : Z) : bool :=
  let Ym := Z.to_N ((AP P - (c - c mod 4)) mod mZ h) in
  let om := lowW Ym h in
  Nat.leb 1 h && Nat.leb h P && (c mod 4 =? 1)%Z && (Ym mod 4 =? 0) &&
  match lastP om with
  | pB | pD =>
    match okS om, okS (removelast om ++ outP (lastP om)) with
    | Some (_, s1), Some (_, s2) => (N.of_nat (P - h) <=? s1) && (N.of_nat (P - h) <=? s2)
    | _, _ => false
    end
  | _ => false
  end.
Definition RangeZ (P : nat) (rz : Z) : Prop :=
  (Z.of_N (RloN P) <= rz /\ 0 <= AP P - (rz - 1) < 2 * 4 ^ Z.of_nat (S P))%Z.
Lemma mZ_pos h : (0 < mZ h)%Z.
Proof. unfold mZ. apply Z.pow_pos_nonneg; lia. Qed.
Lemma mZ_4 h : (mZ h = 4 * 4 ^ Z.of_nat h)%Z.
Proof. unfold mZ. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma mod_mZ_4 h a : ((a mod mZ h) mod 4 = a mod 4)%Z.
Proof.
  symmetry. apply Zmod_div_mod; [lia|apply mZ_pos|]. exists (4 ^ Z.of_nat h)%Z. rewrite mZ_4. lia.
Qed.
Theorem Wok_land P h c r : Wok P h c = true -> (Z.of_N r mod mZ h = c)%Z -> RangeZ P (Z.of_N r) -> LandP P r.
Proof.
  unfold Wok. cbv zeta. set (Ym := Z.to_N ((AP P - (c - c mod 4)) mod mZ h)). set (om := lowW Ym h).
  intros H Hres (Hlo & Hr1 & Hr2).
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H H1].
  apply andb_prop in H as [H H0].
  apply Nat.leb_le in H. apply Nat.leb_le in H0. apply Z.eqb_eq in H1. apply N.eqb_eq in H2.
  pose proof (mZ_pos h) as Hm.
  assert (Hl : lastP om = pB \/ lastP om = pD) by (destruct (lastP om); try discriminate; [left|right]; reflexivity).
  assert (Hok : exists l1 s1 l2 s2, okS om = Some (l1, s1) /\ okS (removelast om ++ outP (lastP om)) = Some (l2, s2) /\
                  N.of_nat (P - h) <= s1 /\ N.of_nat (P - h) <= s2).
  { destruct Hl as [El|El]; rewrite El in H3 |- *;
      (destruct (okS om) as [[l1 s1]|]; [|discriminate]);
      (destruct (okS (removelast om ++ _)) as [[l2 s2]|]; [|discriminate]);
      apply andb_prop in H3; destruct H3 as [A B]; apply N.leb_le in A, B; exists l1, s1, l2, s2; repeat split; assumption. }
  destruct Hok as (l1 & s1 & l2 & s2 & Ek1 & Ek2 & Hs1 & Hs2).
  assert (Hr4 : (Z.of_N r mod 4 = 1)%Z) by (rewrite <- (mod_mZ_4 h), Hres; exact H1).
  assert (Hd : (4 * (Z.of_N r / 4) = Z.of_N r - 1)%Z).
  { pose proof (Z.div_mod (Z.of_N r) 4 ltac:((clear - Hm; lia))). (clear - Hm Hr4 Ym; lia). }
  assert (HY : (Y1 P r = AP P - (Z.of_N r - 1))%Z).
  { unfold Y1. rewrite N2Z.inj_div. change (Z.of_N 4) with 4%Z. (clear - Hd Hm Hr4 Ym; lia). }
  assert (HYm : (Y1 P r mod mZ h = Z.of_N Ym)%Z).
  { unfold Ym. rewrite Z2N.id by (apply Z.mod_pos_bound; exact Hm).
    pose proof (window_res h (AP P) (AP P) (Z.of_N r) c 0 0 eq_refl) as W. fold (mZ h) in W.
    rewrite !Z.add_0_r in W. unfold Y1. rewrite N2Z.inj_div. change (Z.of_N 4) with 4%Z.
    replace (c - c mod 4)%Z with (4 * (c / 4))%Z by (pose proof (Z.div_mod c 4 ltac:((clear - Hm; lia))); (clear - H4 Hm Ym; lia)).
    apply W; [|reflexivity].
    rewrite <- Hres. symmetry. apply Z.mod_mod. (clear - Hm; lia). }
  set (Yn := Z.to_N (Y1 P r)).
  assert (HY0 : (0 <= Y1 P r)%Z) by (clear - HY Hm Hr1 Ym; lia).
  assert (EYn : Z.of_N Yn = Y1 P r) by (unfold Yn; apply Z2N.id; exact HY0).
  assert (EmN : Z.of_N (4 ^ N.of_nat (S h)) = mZ h) by (unfold mZ; rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (HYnm : Yn mod 4 ^ N.of_nat (S h) = Ym).
  { apply N2Z.inj. rewrite N2Z.inj_mod, EmN, EYn. exact HYm. }
  split; [apply N2Z.inj; rewrite N2Z.inj_mod; exact Hr4|].
  split; [(clear - Hlo Hm; lia)|]. split; [exact HY0|]. split; [(clear - EYn H H2 HY HYnm Hm Hr2 Ym Yn; lia)|]. split.
  { rewrite <- (mod_mZ_4 h), HYm. change 4%Z with (Z.of_N 4). rewrite <- N2Z.inj_mod, H2. reflexivity. }
  fold Yn.
  assert (Elow : lowW Yn P = lowW (Yn / 4 ^ N.of_nat h) (P - h) ++ om).
  { replace P with ((P - h) + h)%nat at 1 by (clear - H H0 H2 HYnm Hm Ym Yn; lia). rewrite lowW_app. f_equal.
    unfold om. rewrite <- HYnm. apply lowW_mod. }
  pose proof (last_split om (lastP_nil_inv om Hl)) as Es.
  set (hi := lowW (Yn / 4 ^ N.of_nat h) (P - h)) in *.
  assert (Hhi : NF hi) by apply NF_lowW.
  assert (Lhi : length hi = (P - h)%nat) by apply lowW_length.
  exists (hi ++ removelast om), (lastP om). split; [rewrite <- app_assoc, <- Es; exact Elow|].
  split; [exact Hl|]. split.
  - rewrite <- app_assoc, <- Es. apply (okS_ext_okW hi om l1 s1 Hhi Ek1). rewrite Lhi. exact Hs1.
  - rewrite <- app_assoc. apply (okS_ext_okW hi _ l2 s2 Hhi Ek2). rewrite Lhi. exact Hs2.
Qed.
Fixpoint trailR (Gs : list N) (rr : side) : side :=
  match Gs with
  | [] => rr
  | G2 :: Gs' => [S1]^^6 *> [S0]^^(N.to_nat G2) *> trailR Gs' rr
  end.
Fixpoint crossSt (P : nat) (s n G : N) (Gs : list N) : list N * N * N * N :=
  match Gs with
  | [] => ([], s, n, G)
  | G2 :: Gs' =>
    let r := G - bOf (S P) s in
    let '(Bs, s', n', Ge) := crossSt P (exS P r) (exN P r) (G2 - 4) Gs' in
    (Bs ++ [6 + 3 * s + n], s', n', Ge)
  end.
Definition btoks (Bs : list N) : list nat := flat_map (fun X => [2%nat; N.to_nat X]) Bs.
Definition gz (G2 : N) : Z := (Z.of_N G2 - 4)%Z.
Fixpoint CrossZ (P : nat) (rz : Z) (Gs : list N) : Prop :=
  match Gs with
  | [] => True
  | G2 :: Gs' => (0 <= rz)%Z /\ LandP P (Z.to_N rz) /\ 4096 <= G2 /\ CrossZ P (gz G2 + 4 * rz - KR P) Gs'
  end.
Lemma btoks_app A B : btoks (A ++ B) = btoks A ++ btoks B.
Proof. unfold btoks. apply flat_map_app. Qed.
Lemma trR_ne K r Gs : trR K r Gs <> [].
Proof. destruct Gs; discriminate. Qed.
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
Fixpoint RangeAll (P : nat) (rz : Z) (Gs : list N) : Prop :=
  match Gs with
  | [] => True
  | G2 :: Gs' => RangeZ P rz /\ RangeAll P (gz G2 + 4 * rz - KR P) Gs'
  end.
Definition gapRes (P h : nat) (c : Z) : Z := ((KR P + 4 - 3 * c) mod mZ h)%Z.
Definition GapOK (P h : nat) (c : Z) (G2 : N) : Prop := 4096 <= G2 /\ (Z.of_N G2 mod mZ h = gapRes P h c)%Z.
Lemma res_step P h c rz G2 : (rz mod mZ h = c)%Z -> (Z.of_N G2 mod mZ h = gapRes P h c)%Z ->
  ((gz G2 + 4 * rz - KR P) mod mZ h = c)%Z.
Proof.
  intros Hr Hg. pose proof (mZ_pos h) as Hm. unfold gapRes, gz in *.
  pose proof (Z.div_mod (Z.of_N G2) (mZ h) ltac:(lia)) as D1.
  pose proof (Z.div_mod (KR P + 4 - 3 * c) (mZ h) ltac:(lia)) as D2.
  pose proof (Z.div_mod rz (mZ h) ltac:(lia)) as D3. rewrite Hg in D1. rewrite Hr in D3.
  set (q1 := (Z.of_N G2 / mZ h)%Z) in *. set (q2 := ((KR P + 4 - 3 * c) / mZ h)%Z) in *. set (q3 := (rz / mZ h)%Z) in *.
  set (x := ((KR P + 4 - 3 * c) mod mZ h)%Z) in *.
  assert (E : (Z.of_N G2 - 4 + 4 * rz - KR P = c + (q1 - q2 + 4 * q3) * mZ h)%Z) by lia.
  rewrite E, Z.mod_add by lia. rewrite <- Hr. apply Z.mod_mod. lia.
Qed.
Theorem inv_cross P h c : Wok P h c = true -> forall Gs rz, (rz mod mZ h = c)%Z ->
  Forall (GapOK P h c) Gs -> RangeAll P rz Gs -> CrossZ P rz Gs.
Proof.
  intro HW. induction Gs as [|G2 Gs IH]; intros rz Hr HG HR; [exact I|].
  pose proof (Forall_inv HG) as [Hg1 Hg2]. pose proof (Forall_inv_tail HG) as HG'. cbn [RangeAll] in HR. destruct HR as [HR1 HR2].
  cbn [CrossZ]. assert (H0 : (0 <= rz)%Z) by (destruct HR1 as [A _]; lia).
  split; [exact H0|]. split; [|split; [exact Hg1|]].
  - apply (Wok_land P h c); [exact HW|rewrite Z2N.id by exact H0; exact Hr|rewrite Z2N.id by exact H0; exact HR1].
  - apply IH; [exact (res_step P h c rz G2 Hr Hg2)|exact HG'|exact HR2].
Qed.
Theorem res_keep P h c : forall Gs rz, (rz mod mZ h = c)%Z -> Forall (GapOK P h c) Gs ->
  Forall (fun r => r mod mZ h = c)%Z (trR (KR P) rz (map gz Gs)).
Proof.
  induction Gs as [|G2 Gs IH]; intros rz Hr HG; cbn [map trR]; [repeat constructor; exact Hr|].
  pose proof (Forall_inv HG) as [Hg1 Hg2]. pose proof (Forall_inv_tail HG) as HG'. constructor; [exact Hr|].
  apply IH; [exact (res_step P h c rz G2 Hr Hg2)|exact HG'].
Qed.
Lemma block_res P h c r : (r mod mZ h = c)%Z -> ((KR P + 6 - 3 * r - 2) mod mZ h = gapRes P h c)%Z.
Proof.
  intro Hr. pose proof (mZ_pos h) as Hm. unfold gapRes.
  pose proof (Z.div_mod r (mZ h) ltac:(lia)) as D. rewrite Hr in D.
  replace (KR P + 6 - 3 * r - 2)%Z with (KR P + 4 - 3 * c + (- 3 * (r / mZ h)) * mZ h)%Z by lia.
  apply Z.mod_add. lia.
Qed.
Lemma RangeAll_trR P : forall Gs rz,
  RangeAll P rz Gs <-> Forall (RangeZ P) (removelast (trR (KR P) rz (map gz Gs))).
Proof.
  induction Gs as [|G2 Gs IH]; intro rz; cbn [RangeAll map trR].
  - cbn. split; [constructor|exact (fun _ => I)].
  - assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
      by (intros x l Hl; destruct l; [contradiction|reflexivity]).
    rewrite ERL by apply trR_ne. rewrite IH. split.
    + intros [A B]. constructor; assumption.
    + intro H. inversion H; subst. split; assumption.
Qed.
Definition KUc (P : nat) : Z := (24 * Z.of_N (LpN P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kap P))%Z.
Lemma KUc_ok P : (1 <= P)%nat -> KUc P = KU P /\ KUc P = KR P.
Proof. intro HP. rewrite (KR_KU P HP), (KU_closed P HP). split; reflexivity. Qed.
