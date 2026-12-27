(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d44_to_e24_end_p1 e12_to_e17_bval e17_to_f74_low
 e24_coord_to_coord_p1 e26_to_e485_digits e27_to_xv8_fall.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e103_asc.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3s3_ret lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_ret lin3e20_asc lin3e20_zone lin3e30_carry.
Local Close Scope Z_scope.
Definition FinS (l : side) : Prop := exists L : list run, l = den L 0inf.
Lemma FinS_ls l Bs : FinS l -> FinS (ls l (btoks Bs)).
Proof.
  intros [L ->]. exists (lin3s3_ret.stackN (btoksN Bs) ++ L). rewrite lin3s3_ret.stackN_den, btoks_N. reflexivity.
Qed.
Lemma Walk_ls l0 A B a Rr : Walk (ls l0 (btoks B)) A a Rr = Walk l0 (A ++ B) a Rr.
Proof. unfold Walk. rewrite btoks_app, ls_app3. reflexivity. Qed.
Definition AscWR (P : nat) (s n G : N) (z : list lev) (Rt : list run) (X1 : N) (z' : list lev) (Rt' : list run) : Prop :=
  forall l0, FinS l0 -> exists BsN a Rr,
    Arr l0 [] P s n G (denZ P z Rt) -[tm]->+ Walk l0 BsN a Rr /\ ge2 BsN /\ (2 <= a)%N /\
    gapsR BsN ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) = [S0]^^(N.to_nat (X1 - 2)) *> denZ P z' Rt'.
Definition AscW (P : nat) (X r : Z) (G : N) (z : list lev) (Rt : list run) (X1 : N) (z' : list lev) (Rt' : list run) : Prop :=
  forall s n, (s <= 2 * LpN (S P))%N -> Z.of_N (6 + 3 * s + n) = X -> Z.of_N G = (r + Z.of_N (bOf (S P) s))%Z ->
  AscWR P s n G z Rt X1 z' Rt'.
Lemma ascR_WR P s n G z X1 z' : AscR P s n G z X1 z' -> forall Rt, AscWR P s n G z Rt X1 z' Rt.
Proof.
  intros H Rt l0 _.
  destruct (H Rt []) as (Gs & Rr1 & Bs & s1 & n1 & Ge & BsN & a & Rr & EZ & HX & HE & EG).
  rewrite !app_nil_r in HE.
  destruct (e20_climber_walk l0 P s n G Gs Bs s1 n1 Ge (den Rr1 0inf) BsN a Rr HX HE) as (Run & HB & Ha).
  exists BsN, a, Rr. split; [|split; [exact HB|split; [exact Ha|exact EG]]].
  unfold Arr, denZ. rewrite EZ, trailRuns_den. exact Run.
Qed.
Theorem ascV_W P X r z X1 z' : AscV P X r z X1 z' -> forall G Rt, AscW P X r G z Rt X1 z' Rt.
Proof. intros H G Rt s n Hs EX EG. apply ascR_WR. exact (H s n G Hs EX EG). Qed.
End lin3e103_asc.

Module lin3e108_l1.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e16_child lin3e19_cert lin3e16_turn lin3e13_turn lin3e9_unit lin3e9_inv lin3e12_place lin3e18_geo
 lin3e18_inv lin3e20_zone lin3e26_step Znumtheory Zpow_facts lin3e11_inv lin3e32_scal lin3e33_trunc lin3b2_rle lin3e12_ret lin3e24_end lin3e24_law
 lin3e108_end.
Local Open Scope Z_scope.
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
  { rewrite (split_nth 0%Z rz m ltac:(clear - Hm;lia)) in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  assert (Hrmc : rm mod mZ h = c).
  { rewrite (split_nth 0%Z rz m ltac:(lia)) in Hcls. apply Forall_app in Hcls as [_ Hr]. exact (Forall_inv Hr). }
  pose proof (gap_big P rm HP HL Hrm) as Hgb.
  pose proof (re_at cr rz m Hgeo Hm) as Ere. fold rzp rm re in Ere.
  assert (Hrm0 : (0 <= rm)%Z) by (destruct Hrm as [Hl0 _]; (clear - Hcr0 Hl0 Hres Hrmc P rm; lia)).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (Hnep : rzp <> []).
  { apply firstn_ne; [lia|]. intro E. rewrite E in Hm. cbn in Hm. clear - Hm;lia. }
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
    unfold Gs. rewrite length_app. unfold lin3e11_inv.gapsOf. rewrite length_map. cbn [length]. clear - Hm;lia. }
  assert (Hrho : reOf cr rm mod mZ h = c).
  { pose proof (mZ_pos h) as Hmz. rewrite Erv.
    pose proof (Z.div_mod re (mZ h) ltac:(clear - Hmz re rm;lia)) as D1. rewrite Hcl in D1.
    pose proof (Z.div_mod rm (mZ h) ltac:(clear - Hmz re rm;lia)) as D2. rewrite Hrmc in D2.
    replace (4 * re - 3 * rm) with (c + (4 * (re / mZ h) - 3 * (rm / mZ h)) * mZ h) by (clear - Hcl Hgb Hmz Hrmc P re rm;lia).
    rewrite Z.mod_add by (clear - Hmz re rm;lia). rewrite <- Hcl. apply Z.mod_mod. clear - Hmz re rm;lia. }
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
End lin3e108_l1.

Module lin3xd2_end.
Import lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d27_death lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret lin3e24_end lin3e24_law Znumtheory
 lin3e108_end.
Local Open Scope Z_scope.
Lemma late_chain K H Hw g t Rt (d : Z) : (2 <= K)%nat ->
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  let df := 4 * d + 12 - Z.of_N H in
  Kd (K - 1) + lin3d16_comp.Tthr (K - 1) <= df -> df <= UKg (K - 1) -> Z.even (Kd (K - 1) - df) = true ->
  Z.of_N g = Z.of_N Hw - 4 * df + 12 -> Z.of_N t = 3 * d + 14 ->
  forall j Bs G, Z.of_N G = UKg (S (K + j)) - d ->
  End24 Bs (K + j) (freshN (S (K + j))) 2 G (trailR [H] (trailR [Hw] (den Rt 0inf)))
        (N.of_nat (3 + Z.to_nat (3 * df - 13)) :: N.of_nat (6 * Lp K + 2) :: t :: frB K (S j) ++ Bs)
        (N.of_nat (6 * Lp (K - 1) + 2)) (trRuns (dtr (K - 1)) (endRuns g Rt)).
Proof.
  intros HK HL Hd HH df Hlo Hhi Hev Hg Ht. induction j as [|j IH]; intros Bs G HG.
  - rewrite Nat.add_0_r in *.
    destruct (fresh_gap K G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    set (s := freshN (S K)) in *. set (r := (G - bOf (S K) s)%N) in *.
    assert (Er' : r = Z.to_N (UKg K - d)) by lia.
    rewrite <- Er' in HL.
    pose proof (fun l0 rr => e9_unit K ltac:(lia) s 2 G H l0 rr (fresh_le (S K)) Hb HL HH) as U. cbv zeta in U. fold r in U.
    destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
    set (s' := exS K r) in *. set (n' := exN K r) in *.
    pose proof (KR_UKg K ltac:(lia)) as EKR. pose proof (KR_KU K ltac:(lia)) as EKU.
    pose proof (UKg_le (K - 1) ltac:(lia) 1) as Hmono. replace (K - 1 + 1)%nat with K in Hmono by lia.
    apply (E_cross Bs K s 2 G [H] [(6 + 3 * s + 2)%N] s' n' (H - 4)%N).
    + split; [constructor; [lia|constructor]|]. split; [exact Hs'|]. intros l0 rr.
      destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + 2)) with (6 + 3 * N.to_nat s + N.to_nat 2)%nat by lia. exact Run.
    + cbn [app]. unfold s. rewrite fresh_block. change (frB K 1) with [N.of_nat (6 * Lp (K + 1) + 2)]. cbn [app].
      replace (K + 1)%nat with (S K) by lia.
      replace t with (6 + 3 * s' + n')%N by lia.
      assert (Hb' : (bOf (S (K - 1 + 1)) s' <= H - 4)%N).
      { replace (K - 1 + 1)%nat with K by lia. unfold UKg in *. lia. }
      assert (Hs2 : (s' <= 2 * LpN (S (K - 1 + 1)))%N) by (replace (K - 1 + 1)%nat with K by lia; exact Hs').
      pose proof (lin3e24_coord_p1.e24_band2_window (K - 1) 1 (N.of_nat (6 * Lp (S K) + 2) :: Bs) s' n' (H - 4)%N Hw g Rt ltac:(lia) Hs2 Hb') as X.
      cbv zeta in X.
      assert (Ed : Uout (K - 1 + 1) + Kd (K - 1 + 1) - Z.of_N (H - 4 - bOf (S (K - 1 + 1)) s') = df).
      { replace (K - 1 + 1)%nat with K by (clear - Er' HH HK r s;lia). unfold df. unfold UKg in *. clear - EKR ER Er Er' HH Hhi Hmono df r s s';lia. }
      rewrite Ed in X.
      specialize (X Hlo ltac:(intros i Hi; destruct i as [|[|i]]; [rewrite Nat.add_0_r; unfold UKg in Hhi; (clear - Hhi df;lia)
                                                                 |unfold UKg in Hmono; (clear - Ed Er' HH df r s s';lia)|(clear - Hi df;lia)]) Hev Hg).
      replace (K - 1 + 1)%nat with K in X by lia.
      change (frB (K - 1) 1) with [N.of_nat (6 * Lp (K - 1 + 1) + 2)] in X.
      replace (K - 1 + 1)%nat with K in X by lia. exact X.
  - pose proof (UKg_le K ltac:(lia) (S j)) as Hmono. replace (K + S j)%nat with (S (K + j)) in *  by lia.
    destruct (fresh_gap (S (K + j)) G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    specialize (IH ((6 + 3 * freshN (S (S (K + j))) + 2)%N :: Bs) (G - bOf (S (S (K + j))) (freshN (S (S (K + j)))))%N Er).
    rewrite frB_S, <- app_assoc. cbn [app].
    replace (K + S (S j))%nat with (S (S (K + j))) by lia. rewrite <- (fresh_block (S (S (K + j)))).
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [lia|apply fresh_le|exact Hb|].
    replace (S (K + j) - 1)%nat with (K + j)%nat by lia. exact IH.
Qed.
Theorem late_end K j Bs s n G H Hw g t Rt : (2 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  let df := 4 * d + 12 - Z.of_N H in
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Kd (K - 1) + lin3d16_comp.Tthr (K - 1) <= df -> df <= UKg (K - 1) -> Z.even (Kd (K - 1) - df) = true ->
  Z.of_N g = Z.of_N Hw - 4 * df + 12 -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (trailR [Hw] (den Rt 0inf)))
        (N.of_nat (3 + Z.to_nat (3 * df - 13)) :: N.of_nat (6 * Lp K + 2) :: t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs)
        (N.of_nat (6 * Lp (K - 1) + 2)) (trRuns (dtr (K - 1)) (endRuns g Rt)).
Proof.
  intros HK Hs Hb d df HL Hd HH Hlo Hhi Hev Hg Ht.
  apply (E_desc Bs (K + S j) s n G); [lia|exact Hs|exact Hb|].
  replace (K + S j - 1)%nat with (K + j)%nat by lia.
  replace (K + S j)%nat with (S (K + j)) by lia.
  apply (late_chain K H Hw g t Rt d HK HL Hd HH Hlo Hhi Hev Hg Ht j).
  unfold d. replace (K + S j)%nat with (S (K + j)) by lia. lia.
Qed.
End lin3xd2_end.

Module lin3xd2_trunc.
Import lin3r_rules lin3k_phi lin3b1_jump lin3d16_comp lin3d27_death lin3e16_child lin3e19_cert lin3e16_turn lin3e13_turn lin3e9_unit lin3e9_inv
 lin3e12_place lin3e18_geo lin3e18_inv lin3e20_zone lin3e26_step Znumtheory Zpow_facts lin3e11_inv lin3e32_scal lin3e33_trunc lin3b2_rle lin3e12_ret
 lin3e24_end lin3e24_law lin3e108_end lin3e108_l1 lin3xd2_end.
Local Open Scope Z_scope.
Definition lateGs (K jj : nat) (t e : N) : list N :=
  map (fun b => (b - 2)%N) (rev (frB K jj)) ++ [(t - 2)%N; N.of_nat (6 * Lp K); (e - 2)%N; N.of_nat (6 * Lp (K - 1))].
Definition lateRuns (K jj : nat) (t e g : N) (R1 : list run) : list run :=
  trailRuns (lateGs K jj t e) (trRuns (dtr (K - 1)) (endRuns g R1)).
Lemma newGs_late K jj t e : (1 <= K)%nat ->
  newGs (e :: N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj)) (N.of_nat (6 * Lp (K - 1) + 2)) = (N.of_nat (6 * Lp (K + S jj) + 2), lateGs K jj t e).
Proof.
  intro HK. rewrite newGs_gen. rewrite frB_S. f_equal.
  - change (e :: N.of_nat (6 * Lp K + 2) :: t :: frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)])
      with ((e :: N.of_nat (6 * Lp K + 2) :: t :: frB K jj) ++ [N.of_nat (6 * Lp (K + S jj) + 2)]).
    apply last_last.
  - change (N.of_nat (6 * Lp (K - 1) + 2) :: e :: N.of_nat (6 * Lp K + 2) :: t :: frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)])
      with ([N.of_nat (6 * Lp (K - 1) + 2); e; N.of_nat (6 * Lp K + 2); t] ++ frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)]).
    rewrite !rev_app_distr. cbn [rev app map tl]. unfold lateGs. rewrite map_app. cbn [map]. f_equal. repeat (f_equal; try lia).
Qed.
Section Late33.
Variables (P0 h : nat) (c c1 kp kc : Z).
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
Theorem e33_late k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R R2 Hw cf (m K jj : nat) :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvTv xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  (1 <= m)%nat -> S m = length rz -> (2 <= K)%nat -> (h <= K)%nat -> P = (K + S jj)%nat ->
  den R 0inf = trailR [Hw] (den R2 0inf) ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let d := (UKg P - reOf cr rm)%Z in
  let df := 4 * d + 12 - Z.of_N Gx in
  RangeZ K (UKg K - d) -> (4096 <= Gx)%N ->
  Kd (K - 1) + lin3d16_comp.Tthr (K - 1) <= df -> df <= UKg (K - 1) -> Z.even (Kd (K - 1) - df) = true ->
  (0 <= Z.of_N Hw - 4 * df + 12)%Z ->
  let t := Z.to_N (3 * d + 14) in
  let e := N.of_nat (3 + Z.to_nat (3 * df - 13)) in
  exists cf', cf -[tm]->+ cf' /\
    InvTv x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [reOf cr (last rzp 0%Z)]) (N.of_nat (6 * Lp P))
      (lateRuns K jj t e (Z.to_N (Z.of_N Hw - 4 * df + 12)) R2) lb cf'.
Proof.
  intros HR HI Hm1 Hm2 HK HhK EP ER rzp rm Hcap d df HRg HH Hlo Hhi Hev Hg t e.
  set (re := reOf cr (last rzp 0%Z)). set (s1 := exS P (Z.to_N re)). set (n1 := exN P (Z.to_N re)).
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  pose proof HT as (Hcls & Hrng & Hgeo & _).
  assert (Hm : (1 <= m < length rz)%nat) by lia.
  assert (Hrm : RangeZ P rm).
  { rewrite (split_nth 0%Z rz m ltac:(clear - Hm;lia)) in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  assert (Hrmc : rm mod mZ h = c).
  { rewrite (split_nth 0%Z rz m ltac:(lia)) in Hcls. apply Forall_app in Hcls as [_ Hr]. exact (Forall_inv Hr). }
  pose proof (gap_big P rm HP HL Hrm) as Hgb.
  pose proof (re_at cr rz m Hgeo Hm) as Ere. fold rzp rm re in Ere.
  assert (Hrm0 : (0 <= rm)%Z) by (destruct Hrm as [Hl0 _]; (clear - HH Hcr0 Hl0 Hres Hrmc P d df rm; lia)).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (Hnep : rzp <> []).
  { apply firstn_ne; [(clear - Hm;lia)|]. intro E. rewrite E in Hm. cbn in Hm. lia. }
  destruct (re_class_range P h c cr rzp HP HTp Hnep Hres Hcap) as [Hcl Hrg]. fold re in Hcl, Hrg.
  assert (Hre0 : (0 <= re)%Z) by (destruct Hrg as [Hl0 _]; (clear - Ere HH Hcl Hcr0 Hl0 Hres Hrm0 Hrmc P d df re rm; lia)).
  assert (HLd : LandP P (Z.to_N re)).
  { apply (Wok_land P h c (Z.to_N re) HW); rewrite Z2N.id by exact Hre0; assumption. }
  destruct (e9_child P HP (Z.to_N re) HLd) as (Hs1 & _ & _ & HbO & _).
  rewrite Z2N.id in HbO by exact Hre0. fold s1 in Hs1, HbO.
  assert (Erv : reOf cr rm = (4 * re - 3 * rm)%Z) by (rewrite reOf_val, Ere; ring).
  assert (Hb : (bOf (S P) s1 <= Z.to_N (KR P - 3 * rm))%N) by (clear - HbO Hgb Hre0 Hrm0 Ere Hcr0; lia).
  assert (Ed : (UKg P - Z.of_N (Z.to_N (KR P - 3 * rm) - bOf (S P) s1) = d)%Z).
  { unfold d. rewrite Erv. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia. }
  assert (Esk : skipn (S m) rz = []) by (apply skipn_all2; (clear - Hm2; lia)).
  assert (Hrho : reOf cr rm mod mZ h = c).
  { pose proof (mZ_pos h) as Hmz. rewrite Erv.
    pose proof (Z.div_mod re (mZ h) ltac:(clear - Hmz re rm;lia)) as D1. rewrite Hcl in D1.
    pose proof (Z.div_mod rm (mZ h) ltac:(clear - Hmz re rm;lia)) as D2. rewrite Hrmc in D2.
    replace (4 * re - 3 * rm) with (c + (4 * (re / mZ h) - 3 * (rm / mZ h)) * mZ h) by (clear - Hcl Hgb Hmz Hrmc P re rm;lia).
    rewrite Z.mod_add by (clear - Hmz re rm;lia). rewrite <- Hcl. apply Z.mod_mod. clear - Hmz re rm;lia. }
  assert (HLK : LandP K (Z.to_N (UKg K - d))).
  { replace (UKg K - d) with (reOf cr rm - UKg P + UKg K) by (unfold d; ring).
    apply (land_down P K h c (reOf cr rm) ltac:((clear - HK; lia)) HW HhK ltac:((clear - EP; lia)) Hrho).
    replace (reOf cr rm - UKg P + UKg K) with (UKg K - d) by (unfold d; ring). exact HRg. }
  assert (Hd0 : 0 <= UKg K - d) by (destruct HRg as [Hl0 _]; clear - Hl0; lia).
  assert (Ht : Z.of_N t = 3 * d + 14).
  { unfold t. apply Z2N.id. destruct HRg as (_ & Hy & _). pose proof (AP_UKg K ltac:(clear - HK;lia)) as HA. clear - Hy HA. lia. }
  set (g := Z.to_N (Z.of_N Hw - 4 * df + 12)).
  set (Bs2 := e :: N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj)). set (Y := N.of_nat (6 * Lp (K - 1) + 2)).
  destruct (e33_trunc P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb Hcr0 k0 j Wa rhoa na Wb rhob nb lb xm x0 rz Gx R cf m Bs2 Y
              (trRuns (dtr (K - 1)) (endRuns g R2)) (N.of_nat (6 * Lp P))
              (lateRuns K jj t e g R2) HR HI Hm Hcap) as (cf' & Run & HI' & _).
  - intro Bs.
    assert (ER1 : den (trailRuns (lin3e11_inv.gapsOf P (skipn (S m) rz) ++ [Gx]) R) 0inf = trailR [Gx] (trailR [Hw] (den R2 0inf))).
    { rewrite Esk. cbn [lin3e11_inv.gapsOf map app]. rewrite trailRuns_den, ER. reflexivity. }
    pose proof (late_end K jj Bs s1 n1 (Z.to_N (KR P - 3 * rm)) Gx Hw g t R2 HK) as X.
    rewrite <- EP in X. cbv zeta in X. rewrite Ed in X. fold df in X.
    specialize (X Hs1 Hb HLK Hd0 HH Hlo Hhi Hev ltac:(unfold g; rewrite Z2N.id by exact Hg; reflexivity) Ht).
    unfold Bs2. cbn [app].
    exact (eq_ind_r (fun v => End24 Bs P s1 n1 (Z.to_N (KR P - 3 * rm)) v
              (e :: N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) Y
              (trRuns (dtr (K - 1)) (endRuns g R2))) X ER1).
  - unfold lateRuns. rewrite gapsR_new, trailRuns_den. unfold Bs2, Y. rewrite (newGs_late K jj t e ltac:(clear - HK;lia)). cbn [fst snd]. rewrite <- EP.
    replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (N.of_nat (6 * Lp P))) by (clear; lia). reflexivity.
  - exists cf'. split; [exact Run|exact HI'].
Qed.
End Late33.
End lin3xd2_trunc.

Module lin3xv8_ftr.
(* The nested late crossing in the trail's invariant, for any chain of nested falls (lin3xv8_fall.Fall). The first token dies at marker K; the fall
   leaves the blocks bs and the dead train of Lf markers. *)
Import lin3r_rules lin3k_phi lin3b1_jump lin3d16_comp lin3d27_death lin3e16_child lin3e19_cert lin3e16_turn lin3e13_turn lin3e9_unit lin3e9_inv
 lin3e12_place lin3e18_geo lin3e18_inv lin3e20_zone lin3e26_step Znumtheory Zpow_facts lin3e11_inv lin3e32_scal lin3e33_trunc lin3b2_rle lin3e12_ret
 lin3e24_end lin3e24_law lin3e108_end lin3e108_l1 lin3xd2_end lin3xv8_fall.
Local Open Scope Z_scope.
Definition fallGs (K jj : nat) (t : N) (bs : list N) (Lf : nat) : list N :=
  map (fun b => (b - 2)%N) (rev (frB K jj)) ++ (t - 2)%N :: map (fun b => (b - 2)%N) (rev bs) ++ [N.of_nat (6 * Lp Lf)].
Definition fallRuns (K jj : nat) (t : N) (bs : list N) (Lf : nat) (g : N) (Hr : list N) (R1 : list run) : list run :=
  trailRuns (fallGs K jj t bs Lf) (trRuns (dtr Lf) (endRuns g (trailRuns Hr R1))).
Lemma newGs_fall bs K jj t Lf : (1 <= K)%nat ->
  newGs (bs ++ t :: frB K (S jj)) (N.of_nat (6 * Lp Lf + 2)) = (N.of_nat (6 * Lp (K + S jj) + 2), fallGs K jj t bs Lf).
Proof.
  intro HK. rewrite newGs_gen. rewrite (frB_S K jj). unfold fallGs. f_equal.
  - replace (bs ++ t :: frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)])
      with ((bs ++ t :: frB K jj) ++ [N.of_nat (6 * Lp (K + S jj) + 2)]) by (rewrite <- app_assoc; reflexivity).
    apply last_last.
  - replace (N.of_nat (6 * Lp Lf + 2) :: bs ++ t :: frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)])
      with ([N.of_nat (6 * Lp Lf + 2)] ++ bs ++ [t] ++ frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)]) by reflexivity.
    rewrite !rev_app_distr. cbn [rev app map tl]. rewrite <- !app_assoc. rewrite !map_app. cbn [map app].
    repeat (f_equal; try lia).
Qed.
Section Late33.
Variables (P0 h : nat) (c c1 kp kc : Z).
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
Theorem e33_fallE k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R R2 Hs bs Lf g Hq cf (m K jj : nat) : (2 <= K)%nat ->
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvTv xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  (1 <= m)%nat -> S m = length rz -> (2 <= K)%nat -> (h <= K)%nat -> P = (K + S jj)%nat ->
  den R 0inf = trailR Hs (den R2 0inf) ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let d := (UKg P - reOf cr rm)%Z in
  let df := 4 * d + 12 - Z.of_N Gx in
  RangeZ K (UKg K - d) -> (4096 <= Gx)%N ->
  0 <= df <= UKg K -> Fall K df Hs bs Lf g Hq ->
  let t := Z.to_N (3 * d + 14) in
  exists cf', cf -[tm]->+ cf' /\
    InvTv x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [reOf cr (last rzp 0%Z)]) (N.of_nat (6 * Lp P))
      (fallRuns K jj t bs Lf g Hq R2) lb cf'.
Proof.
  intros HK2 HR HI Hm1 Hm2 HK HhK EP ER rzp rm Hcap d df HRg HH Hdf HF t.
  set (re := reOf cr (last rzp 0%Z)). set (s1 := exS P (Z.to_N re)). set (n1 := exN P (Z.to_N re)).
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  pose proof HT as (Hcls & Hrng & Hgeo & _).
  assert (Hm : (1 <= m < length rz)%nat) by lia.
  assert (Hrm : RangeZ P rm).
  { rewrite (split_nth 0%Z rz m ltac:(lia)) in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  assert (Hrmc : rm mod mZ h = c).
  { rewrite (split_nth 0%Z rz m ltac:(lia)) in Hcls. apply Forall_app in Hcls as [_ Hr]. exact (Forall_inv Hr). }
  pose proof (gap_big P rm HP HL Hrm) as Hgb.
  pose proof (re_at cr rz m Hgeo Hm) as Ere. fold rzp rm re in Ere.
  assert (Hrm0 : (0 <= rm)%Z) by (destruct Hrm as [Hl0 _]; (clear - HH Hcr0 Hdf Hl0 Hres Hrmc P d df rm; lia)).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (Hnep : rzp <> []).
  { apply firstn_ne; [(clear - Hm;lia)|]. intro E. rewrite E in Hm. cbn in Hm. lia. }
  destruct (re_class_range P h c cr rzp HP HTp Hnep Hres Hcap) as [Hcl Hrg]. fold re in Hcl, Hrg.
  assert (Hre0 : (0 <= re)%Z) by (destruct Hrg as [Hl0 _]; (clear - Ere HH Hcl Hcr0 Hdf Hl0 Hres Hrm0 Hrmc P d df re rm; lia)).
  assert (HLd : LandP P (Z.to_N re)).
  { apply (Wok_land P h c (Z.to_N re) HW); rewrite Z2N.id by exact Hre0; assumption. }
  destruct (e9_child P HP (Z.to_N re) HLd) as (Hs1 & _ & _ & HbO & _).
  rewrite Z2N.id in HbO by exact Hre0. fold s1 in Hs1, HbO.
  assert (Erv : reOf cr rm = (4 * re - 3 * rm)%Z) by (rewrite reOf_val, Ere; ring).
  assert (Hb : (bOf (S P) s1 <= Z.to_N (KR P - 3 * rm))%N) by (clear - HbO Hgb Hre0 Hrm0 Ere Hcr0; lia).
  assert (Ed : (UKg P - Z.of_N (Z.to_N (KR P - 3 * rm) - bOf (S P) s1) = d)%Z).
  { unfold d. rewrite Erv. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia. }
  assert (Esk : skipn (S m) rz = []) by (apply skipn_all2; (clear - Hm2; lia)).
  assert (Hrho : reOf cr rm mod mZ h = c).
  { pose proof (mZ_pos h) as Hmz. rewrite Erv.
    pose proof (Z.div_mod re (mZ h) ltac:(clear - Hmz re rm;lia)) as D1. rewrite Hcl in D1.
    pose proof (Z.div_mod rm (mZ h) ltac:(clear - Hmz re rm;lia)) as D2. rewrite Hrmc in D2.
    replace (4 * re - 3 * rm) with (c + (4 * (re / mZ h) - 3 * (rm / mZ h)) * mZ h) by (clear - Hcl Hgb Hmz Hrmc P re rm;lia).
    rewrite Z.mod_add by (clear - Hmz re rm;lia). rewrite <- Hcl. apply Z.mod_mod. clear - Hmz re rm;lia. }
  assert (HLK : LandP K (Z.to_N (UKg K - d))).
  { replace (UKg K - d) with (reOf cr rm - UKg P + UKg K) by (unfold d; ring).
    apply (land_down P K h c (reOf cr rm) ltac:(clear - HK; lia) HW HhK ltac:(clear - EP; lia) Hrho).
    replace (reOf cr rm - UKg P + UKg K) with (UKg K - d) by (unfold d; ring). exact HRg. }
  assert (Hd0 : 0 <= UKg K - d) by (destruct HRg as [Hl0 _]; clear - Hl0; lia).
  assert (Ht : Z.of_N t = 3 * d + 14).
  { unfold t. apply Z2N.id. destruct HRg as (_ & Hy & _). pose proof (AP_UKg K ltac:(clear - HK;lia)) as HA. clear - Hy HA. lia. }
  set (Bs2 := bs ++ t :: frB K (S jj)). set (Y := N.of_nat (6 * Lp Lf + 2)).
  destruct (e33_trunc P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb Hcr0 k0 j Wa rhoa na Wb rhob nb lb xm x0 rz Gx R cf m Bs2 Y
              (trRuns (dtr Lf) (endRuns g (trailRuns Hq R2))) (N.of_nat (6 * Lp P))
              (fallRuns K jj t bs Lf g Hq R2) HR HI Hm Hcap) as (cf' & Run & HI' & _).
  - intro Bs.
    assert (ER1 : den (trailRuns (lin3e11_inv.gapsOf P (skipn (S m) rz) ++ [Gx]) R) 0inf = trailR [Gx] (trailR Hs (den R2 0inf))).
    { rewrite Esk. cbn [lin3e11_inv.gapsOf map app]. rewrite trailRuns_den, ER. reflexivity. }
    pose proof (fall_endD K jj Bs s1 n1 (Z.to_N (KR P - 3 * rm)) Gx Hs bs Lf g Hq t R2 HK2) as X. cbv zeta in X.
    rewrite <- EP in X. rewrite Ed in X. fold df in X.
    specialize (X Hs1 Hb HLK Hd0 HH Hdf HF Ht).
    unfold Bs2.
    replace (bs ++ t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) with ((bs ++ t :: frB K (S jj)) ++ (6 + 3 * s1 + n1)%N :: Bs) in X by (rewrite <- app_assoc; reflexivity).
    exact (eq_ind_r (fun v => End24 Bs P s1 n1 (Z.to_N (KR P - 3 * rm)) v
              ((bs ++ t :: frB K (S jj)) ++ (6 + 3 * s1 + n1)%N :: Bs) Y
              (trRuns (dtr Lf) (endRuns g (trailRuns Hq R2)))) X ER1).
  - unfold fallRuns. rewrite gapsR_new, trailRuns_den. unfold Bs2, Y. rewrite (newGs_fall bs K jj t Lf ltac:(clear - HK;lia)). cbn [fst snd]. rewrite <- EP.
    replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (N.of_nat (6 * Lp P))) by (clear; lia). reflexivity.
  - exists cf'. split; [exact Run|exact HI'].
Qed.
End Late33.
End lin3xv8_ftr.
