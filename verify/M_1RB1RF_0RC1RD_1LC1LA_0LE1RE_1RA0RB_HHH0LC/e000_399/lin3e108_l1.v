From BusyCoq Require TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3e16_child lin3e19_cert.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e16_turn lin3e13_turn lin3e9_unit lin3e9_inv lin3e12_place lin3e18_geo lin3e18_inv lin3e20_zone lin3e26_step.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e11_inv lin3e32_scal lin3e33_trunc lin3b2_rle lin3e12_ret lin3e24_end lin3e24_law lin3e108_end.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition leanGs (K jj : nat) (t : N) : list N :=
  map (fun b => (b - 2)%N) (rev (frB K jj)) ++ [(t - 2)%N; N.of_nat (6 * Lp K)].
Definition leanRuns (K jj : nat) (t g : N) (R1 : list run) : list run :=
  trailRuns (leanGs K jj t) (trRuns (dtr K) (endRuns g R1)).
Lemma last_cons108 {A} (X : A) Bs Y : last (X :: Bs) Y = last Bs X.
Proof. revert X Y. induction Bs as [|B Bs IH]; intros X Y; [reflexivity|]. change (last (X :: B :: Bs) Y) with (last (B :: Bs) Y). rewrite (IH B Y), (IH B X). reflexivity. Qed.
Lemma newGs_gen : forall Bs Y, newGs Bs Y = (last Bs Y, tl (map (fun b => (b - 2)%N) (rev (Y :: Bs)))).
Proof.
  induction Bs as [|X Bs IH]; intro Y; [reflexivity|].
  cbn [newGs]. rewrite IH, last_cons108. f_equal.
  change (rev (Y :: X :: Bs)) with (rev (X :: Bs) ++ [Y]). rewrite map_app. cbn [map].
  destruct (map (fun b => (b - 2)%N) (rev (X :: Bs))) as [|z zs] eqn:E; [|reflexivity].
  apply (f_equal (@length N)) in E. rewrite length_map, length_rev in E. discriminate.
Qed.
Lemma newGs_lean K jj t :
  newGs (t :: frB K (S jj)) (N.of_nat (6 * Lp K + 2)) = (N.of_nat (6 * Lp (K + S jj) + 2), leanGs K jj t).
Proof.
  rewrite newGs_gen. rewrite frB_S. f_equal.
  - change (t :: frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)]) with ((t :: frB K jj) ++ [N.of_nat (6 * Lp (K + S jj) + 2)]).
    apply last_last.
  - change (N.of_nat (6 * Lp K + 2) :: t :: frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)])
      with ([N.of_nat (6 * Lp K + 2); t] ++ frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)]).
    rewrite !rev_app_distr. cbn [rev app map tl]. unfold leanGs. rewrite map_app. cbn [map]. f_equal. f_equal. f_equal. lia.
Qed.
Lemma skipn_nth108 {A} (l : list A) (d : A) : forall n, (n < length l)%nat -> skipn n l = nth n l d :: skipn (S n) l.
Proof.
  induction l as [|x l IH]; intros n Hn; [cbn in Hn; lia|].
  destruct n as [|n]; [reflexivity|]. cbn [length] in Hn. cbn [skipn nth]. apply IH. lia.
Qed.
Lemma gaps_skip108 P rz Gx k : (k <= length rz)%nat ->
  lin3e11_inv.gapsOf P (skipn k rz) ++ [Gx] = skipn k (lin3e11_inv.gapsOf P rz ++ [Gx]).
Proof.
  intro Hk. unfold lin3e11_inv.gapsOf. rewrite skipn_app, skipn_map, length_map.
  replace (k - length rz)%nat with 0%nat by lia. reflexivity.
Qed.
Section Lean33.
Variables (P0 h : nat) (c c1 kp kc : Z).
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : (30 * cr = 22185 * (30 * FF P0 - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc (debc P0) 0)%Z.
Hypothesis Hres : ((cr + 255 * c) mod mZ h = 0)%Z.
Hypothesis HU0 : (0 <= U16 P0)%Z.
Hypothesis HP0 : (2 <= P0)%nat.
Hypothesis Hdeb : debB P0 = true.
Hypothesis Hcr0 : (0 <= cr)%Z.
Let HP : (1 <= P)%nat. Proof. unfold P. lia. Qed.
Notation InvTv := (InvT P0 h c c1 kp kc cr).
Theorem e33_lean k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R cf (m K jj : nat) :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvTv xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  (1 <= m)%nat -> (S m <= length rz)%nat -> (1 <= K)%nat -> (h <= K)%nat -> P = (K + S jj)%nat ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  let Gs := lin3e11_inv.gapsOf P rz ++ [Gx] in
  let H := nth (S m) Gs 0%N in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let d := (UKg P - reOf cr rm)%Z in
  RangeZ K (UKg K - d) -> (4096 <= H)%N -> (0 <= Z.of_N H - 4 * d - 12)%Z ->
  let t := Z.to_N (3 * d + 14) in
  exists cf', cf -[tm]->+ cf' /\
    InvTv x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [reOf cr (last rzp 0%Z)]) (N.of_nat (6 * Lp P))
      (leanRuns K jj t (Z.to_N (Z.of_N H - 4 * d - 12)) (trailRuns (skipn (S (S m)) Gs) R)) lb cf'.
Proof.
  intros HR HI Hm1 Hm2 HK HhK EP rzp rm Gs H Hcap d HRg HH Hg t.
  set (re := reOf cr (last rzp 0%Z)). set (s1 := exS P (Z.to_N re)). set (n1 := exN P (Z.to_N re)).
  set (Rt := trailRuns (skipn (S (S m)) Gs) R).
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  pose proof HT as (Hcls & Hrng & Hgeo & _).
  assert (Hm : (1 <= m < length rz)%nat) by lia.
  assert (Hrm : RangeZ P rm).
  { rewrite (split_nth 0%Z rz m ltac:(lia)) in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  assert (Hrmc : rm mod mZ h = c).
  { rewrite (split_nth 0%Z rz m ltac:(lia)) in Hcls. apply Forall_app in Hcls as [_ Hr]. exact (Forall_inv Hr). }
  pose proof (gap_big P rm HP HL Hrm) as Hgb.
  pose proof (re_at cr rz m Hgeo Hm) as Ere. fold rzp rm re in Ere.
  assert (Hrm0 : (0 <= rm)%Z) by (destruct Hrm as [Hl0 _]; (clear - Hcr0 Hl0 Hres Hrmc P rm; lia)).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (Hnep : rzp <> []).
  { apply firstn_ne; [lia|]. intro E. rewrite E in Hm. cbn in Hm. lia. }
  destruct (re_class_range P h c cr rzp HP HTp Hnep Hres Hcap) as [Hcl Hrg]. fold re in Hcl, Hrg.
  assert (Hre0 : (0 <= re)%Z) by (destruct Hrg as [Hl0 _]; (clear - Ere Hcl Hcr0 Hl0 Hres Hrm0 Hrmc P re rm; lia)).
  assert (HLd : LandP P (Z.to_N re)).
  { apply (Wok_land P h c (Z.to_N re) HW); rewrite Z2N.id by exact Hre0; assumption. }
  destruct (e9_child P HP (Z.to_N re) HLd) as (Hs1 & _ & _ & HbO & _).
  rewrite Z2N.id in HbO by exact Hre0. fold s1 in Hs1, HbO.
  assert (Erv : reOf cr rm = (4 * re - 3 * rm)%Z) by (rewrite reOf_val, Ere; ring).
  assert (Hb : (bOf (S P) s1 <= Z.to_N (KR P - 3 * rm))%N) by (clear - HbO Hgb Hre0 Hrm0 Ere Hcr0; lia).
  assert (Ed : (UKg P - Z.of_N (Z.to_N (KR P - 3 * rm) - bOf (S P) s1) = d)%Z).
  { unfold d. rewrite Erv. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia. }
  assert (Esk : lin3e11_inv.gapsOf P (skipn (S m) rz) ++ [Gx] = H :: skipn (S (S m)) Gs).
  { rewrite (gaps_skip108 P rz Gx (S m) Hm2). fold Gs. apply skipn_nth108.
    unfold Gs. rewrite length_app. unfold lin3e11_inv.gapsOf. rewrite length_map. cbn [length]. lia. }
  assert (Hrho : reOf cr rm mod mZ h = c).
  { pose proof (mZ_pos h) as Hmz. rewrite Erv.
    pose proof (Z.div_mod re (mZ h) ltac:(lia)) as D1. rewrite Hcl in D1.
    pose proof (Z.div_mod rm (mZ h) ltac:(lia)) as D2. rewrite Hrmc in D2.
    replace (4 * re - 3 * rm) with (c + (4 * (re / mZ h) - 3 * (rm / mZ h)) * mZ h) by lia.
    rewrite Z.mod_add by lia. rewrite <- Hcl. apply Z.mod_mod. lia. }
  assert (HLK : LandP K (Z.to_N (UKg K - d))).
  { replace (UKg K - d) with (reOf cr rm - UKg P + UKg K) by (unfold d; ring).
    apply (land_down P K h c (reOf cr rm) HK HW HhK ltac:((clear - EP; lia)) Hrho).
    replace (reOf cr rm - UKg P + UKg K) with (UKg K - d) by (unfold d; ring). exact HRg. }
  assert (Hd0 : 0 <= UKg K - d) by (destruct HRg as [Hl0 _]; clear - Hl0; lia).
  assert (Ht : Z.of_N t = 3 * d + 14).
  { unfold t. apply Z2N.id. destruct HRg as (_ & Hy & _). pose proof (AP_UKg K HK) as HA. clear - Hy HA. lia. }
  set (g := Z.to_N (Z.of_N H - 4 * d - 12)).
  set (Bs2 := t :: frB K (S jj)). set (Y := N.of_nat (6 * Lp K + 2)).
  destruct (e33_trunc P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb Hcr0 k0 j Wa rhoa na Wb rhob nb lb xm x0 rz Gx R cf m Bs2 Y
              (trRuns (dtr K) (endRuns g Rt)) (N.of_nat (6 * Lp P))
              (leanRuns K jj t g Rt) HR HI Hm Hcap) as (cf' & Run & HI' & _).
  - intro Bs.
    assert (ER1 : den (trailRuns (lin3e11_inv.gapsOf P (skipn (S m) rz) ++ [Gx]) R) 0inf = trailR [H] (den Rt 0inf)).
    { rewrite Esk. unfold Rt. change (trailRuns (H :: skipn (S (S m)) Gs) R) with (trailRuns [H] (trailRuns (skipn (S (S m)) Gs) R)).
      rewrite !trailRuns_den. reflexivity. }
    pose proof (lean_end K jj Bs s1 n1 (Z.to_N (KR P - 3 * rm)) H g t Rt HK) as X.
    rewrite <- EP in X. cbv zeta in X. rewrite Ed in X.
    specialize (X Hs1 Hb HLK Hd0 HH ltac:(unfold g; rewrite Z2N.id by exact Hg; reflexivity) Ht).
    exact (eq_ind_r (fun v => End24 Bs P s1 n1 (Z.to_N (KR P - 3 * rm)) v (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) Y
                                 (trRuns (dtr K) (endRuns g Rt))) X ER1).
  - unfold leanRuns. rewrite gapsR_new, trailRuns_den. unfold Bs2, Y. rewrite newGs_lean. cbn [fst snd]. rewrite <- EP.
    replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (N.of_nat (6 * Lp P))) by (clear; lia). reflexivity.
  - exists cf'. split; [exact Run|exact HI'].
Qed.
End Lean33.
