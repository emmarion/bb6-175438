From BusyCoq Require BB62 Helper.
From L3 Require lin3d25_window lin3e0_fastphi lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3b2_rle lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_inv2 lin3e12_place lin3e12_ret lin3e20_asc lin3e20_zone lin3e30_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma ascR_place P s n G Gs ob z Bs s1 n1 Ge g : 1 <= P -> Crosses P s n G Gs Bs s1 n1 Ge -> placeB P s1 Ge = Some g ->
  AscR P s n G ((Gs, None, ob) :: z) (fst (newGs Bs (6 + 3 * s1 + n1)%N))
       ((snd (newGs Bs (6 + 3 * s1 + n1)%N) ++ [(6 * lin3e0_fastphi.LpF P)%N], Some g, ob) :: z).
Proof.
  intros HP HX EPl Rt Bs0. set (Rz := runsZ (Pnx P) z Rt).
  exists (Gs). exists (runsB P ob Rz). exists (Bs). exists (s1). exists (n1). exists (Ge). exists ((6 + 3 * s1 + n1)%N :: Bs).
  exists (N.of_nat (6 * Lp P + 2)). exists (trRuns (dtr P) (endRuns g (runsB P ob Rz))).
  split; [reflexivity|]. split; [exact HX|]. split.
  - apply (End_place (Bs ++ Bs0) P s1 n1 Ge g (runsB P ob Rz) HP EPl).
  - rewrite gapsR_cons.
    pose proof (gapsR_new Bs (6 + 3 * s1 + n1)%N
                  ([S1]^^6 *> [S0]^^(N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) *>
                   den (trRuns (dtr P) (endRuns g (runsB P ob Rz))) 0inf)) as E.
    rewrite E, denZ_cons, trailR_app, trailR_one. change (runsA P (Some g) ?x) with (trRuns (dtr P) (endRuns g x)).
    rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (6 * N.of_nat (Lp P))) by lia. reflexivity.
Qed.
Lemma newGs_vals : forall Bs Y X L, map Z.of_N (rev Bs) ++ [Z.of_N Y] = X :: L ->
  Z.of_N (fst (newGs Bs Y)) = X /\ snd (newGs Bs Y) = map (fun b => Z.to_N (b - 2)) L.
Proof.
  induction Bs as [|B Bs IH]; intros Y X L E.
  - cbn in E. injection E as E1 E2. subst. cbn. split; reflexivity.
  - cbn [rev] in E. rewrite map_app in E. cbn [map] in E.
    destruct (@exists_last _ L) as (L' & y & EL).
    { intro; subst L. apply (f_equal (@length Z)) in E. rewrite !app_length in E. cbn in E. lia. }
    subst L. rewrite app_comm_cons in E. apply app_inj_tail in E as [E1 E2].
    cbn [newGs]. destruct (newGs Bs B) as [X1 gs] eqn:EN. specialize (IH B X L' E1). rewrite EN in IH.
    cbn [fst snd] in IH |- *. destruct IH as [I1 I2]. split; [exact I1|]. rewrite map_app, I2. cbn [map].
    f_equal. f_equal. rewrite <- E2. lia.
Qed.
Theorem ascV_place2 P X r Gs ob z : 1 <= P -> CrossZ2 P r Gs ->
  let re := rAt (KR P) r (map gz Gs) in
  let UKP := (lin3d25_window.UoN P + lin3s6_kd.KdC P)%Z in
  (0 <= re)%Z -> (0 <= re - UKP)%Z ->
  AscV P X r ((Gs, None, ob) :: z) (Z.to_N X)
       ((map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs))) ++ [(6 * lin3e0_fastphi.LpF P)%N],
         Some (Z.to_N (re - UKP)), ob) :: z).
Proof.
  intros HP HCZ re UKP Hre Hg s n G Hs EX EG.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  pose proof (e12_cross2 P HP Gs s n G 0inf 0inf Hs HCZ) as E12.
  pose proof (crosses2 P Gs s n G HP Hs HCZ) as HX.
  destruct (crossSt2 P s n G Gs) as [[[Bs s1] n1] Ge]. destruct E12 as (Hs1 & ERe & EBl & _).
  rewrite Er in ERe, EBl. fold re in ERe.
  assert (EPl : placeB P s1 Ge = Some (Z.to_N (re - UKP))).
  { unfold placeB.
    assert (E1 : ((s1 <=? 2 * LpN (S P)) && (bOf (S P) s1 <=? Ge))%N = true).
    { apply andb_true_intro. split; apply N.leb_le; [exact Hs1|]. clear - ERe Hre. lia. }
    rewrite E1. cbv zeta.
    assert (E2 : (Z.of_N (Ge - bOf (S P) s1) - lin3d25_window.UoN P - lin3s6_kd.KdC P = re - UKP)%Z).
    { unfold UKP. revert ERe Hre. generalize re, (bOf (S P) s1), (lin3d25_window.UoN P), (lin3s6_kd.KdC P). clear. intros. lia. }
    rewrite E2. destruct (Z.leb_spec 0 (re - UKP)) as [_|Hn]; [reflexivity|].
    exfalso. revert Hg Hn. generalize (re - UKP)%Z. clear. intros. lia. }
  pose proof (ascR_place P s n G Gs ob z Bs s1 n1 Ge _ HP HX EPl) as HA.
  rewrite EX in EBl.
  destruct (newGs_vals Bs (6 + 3 * s1 + n1)%N _ _ EBl) as [F1 F2].
  rewrite F2, map_map in HA.
  assert (EF : fst (newGs Bs (6 + 3 * s1 + n1)%N) = Z.to_N X) by (rewrite <- F1, N2Z.id; reflexivity).
  rewrite EF in HA.
  assert (EM : map (fun x : Z => Z.to_N (KU P + 6 - 3 * x - 2)) (removelast (trR (KR P) r (map gz Gs))) =
               map (fun x : Z => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs)))).
  { apply map_ext. intro x. f_equal. lia. }
  rewrite EM in HA. exact HA.
Qed.
