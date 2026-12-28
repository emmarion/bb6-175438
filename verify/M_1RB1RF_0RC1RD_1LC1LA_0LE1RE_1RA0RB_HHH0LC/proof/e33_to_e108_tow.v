(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e108_to_xv8_fall
 e12_to_e12_place e15_to_e17_bval e26_to_e34_link e27_to_e38_up e40_to_e273_merge e9_to_e16_pi r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e33_trunc.
Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child
 lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e20_asc lin3e20_zone lin3e26_step lin3e26_chk lin3e24_end lin3e32_scal.
Lemma split_nth {A} (d : A) : forall (l : list A) m, m < length l -> l = firstn m l ++ nth m l d :: skipn (S m) l.
Proof.
  induction l as [|x l IH]; intros m Hm; [cbn in Hm; lia|].
  destruct m as [|m]; [reflexivity|]. cbn [firstn nth skipn app]. f_equal. apply IH. cbn in Hm. lia.
Qed.
Lemma last_cons_ne {A} (x : A) l d : l <> [] -> last (x :: l) d = last l d.
Proof. destruct l; [congruence|reflexivity]. Qed.
Lemma firstn_ne {A} (l : list A) m : 1 <= m -> l <> [] -> firstn m l <> [].
Proof. destruct m; [lia|]. destruct l; [congruence|discriminate]. Qed.
Lemma hd_firstn {A} (d : A) (l : list A) m : 1 <= m -> hd d (firstn m l) = hd d l.
Proof. destruct m; [lia|]. destruct l; reflexivity. Qed.
Lemma geo_step cr : forall rz m, Geo cr rz -> 1 <= m < length rz ->
  (256 * vv cr (nth m rz 0) = 1021 * vv cr (last (firstn m rz) 0))%Z.
Proof.
  induction rz as [|r rz IH]; intros m HG Hm; [cbn in Hm; lia|].
  destruct m as [|m]; [lia|]. destruct rz as [|r2 rz]; [cbn in Hm; lia|].
  destruct HG as [E HG]. destruct m as [|m]; [exact E|].
  change (nth (S (S m)) (r :: r2 :: rz) 0%Z) with (nth (S m) (r2 :: rz) 0%Z).
  change (firstn (S (S m)) (r :: r2 :: rz)) with (r :: firstn (S m) (r2 :: rz)).
  rewrite last_cons_ne by discriminate. apply IH; [exact HG|]. cbn [length] in *. lia.
Qed.
Lemma re_at cr rz m : Geo cr rz -> 1 <= m < length rz ->
  reOf cr (last (firstn m rz) 0%Z) = (256 * nth m rz 0 + cr)%Z.
Proof.
  intros HG Hm. pose proof (geo_step cr rz m HG Hm) as E. rewrite reOf_val. unfold vv in E. lia.
Qed.
Fixpoint runsT (P : nat) (objs : list (N * list N)) (R : list run) : list run :=
  match objs with
  | [] => R
  | (y, Gs) :: t => runsA P (Some y) (trailRuns Gs (runsT P t R))
  end.
Section Trunc.
Variables (P0 h : nat) (c c1 kp kc : Z).
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : (30 * cr = 22185 * (30 * FF P0 - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc (debc P0) 0)%Z.
Hypothesis Hres : ((cr + 255 * c) mod mZ h = 0)%Z.
Hypothesis HU0 : (0 <= U16 P0)%Z.
Hypothesis HP0 : 2 <= P0.
Hypothesis Hdeb : debB P0 = true.
Hypothesis Hcr0 : (0 <= cr)%Z.
Let HP : 1 <= P. Proof. unfold P. lia. Qed.
Let UK := (lin3d25_window.UoN P + lin3s6_kd.KdC P)%Z.
Definition InvT (xm x0 : Z) (rz : list Z) (Gx : N) (R : list run) (l : side) (cf : Q * tape) : Prop :=
  exists X0, St26 P0 l X0 (map (fB P0) rz) Gx None None [] R cf /\ (2 <= X0)%N /\ rz <> [] /\ TrG P h c cr rz /\
    (30 * hd 0%Z rz = R30 P0 c1 kp kc (debc P0) xm)%Z /\ (30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0)%Z.
Lemma StT_prefix l X0 Xs1 X Xs2 Gx R cf : (2 <= X)%N -> ge2 Xs2 ->
  St26 P0 l X0 (Xs1 ++ X :: Xs2) Gx None None [] R cf ->
  St26 P0 l X0 Xs1 (X - 2) None None [] (trailRuns (map (fun Y => (Y - 2)%N) Xs2 ++ [Gx]) R) cf.
Proof.
  intros HX HXs (Bs2 & a & Rr & HB & Ha & E & EG).
  exists (Bs2 ++ rev (X :: Xs2)), a, Rr.
  split; [apply Forall_app; split; [exact HB|apply Forall_rev; constructor; assumption]|].
  split; [exact Ha|]. split.
  - rewrite E. f_equal. rewrite <- app_assoc. f_equal.
    cbn [rev]. rewrite rev_app_distr. cbn [rev]. rewrite <- !app_assoc. reflexivity.
  - rewrite gapsR_app, EG.
    change (den (runsA (2 * P0 + 2) None (runsB (2 * P0 + 2) None (runsZ (Pnx (2 * P0 + 2)) [] R))) 0inf) with (den R 0inf).
    change (den (runsA (2 * P0 + 2) None (runsB (2 * P0 + 2) None (runsZ (Pnx (2 * P0 + 2)) []
              (trailRuns (map (fun Y => (Y - 2)%N) Xs2 ++ [Gx]) R)))) 0inf)
      with (den (trailRuns (map (fun Y => (Y - 2)%N) Xs2 ++ [Gx]) R) 0inf).
    rewrite gapsR_trail, trailRuns_den, trailR_app, trailR_one. reflexivity.
Qed.
Lemma fB_big r : RangeZ P r -> (4098 <= fB P0 r)%N /\ (fB P0 r - 2)%N = Z.to_N (KR P + 4 - 3 * r).
Proof.
  intro Hr. pose proof (gap_big P r HP HL Hr) as Hb. unfold fB. fold P. split; lia.
Qed.
(* the last gap rm: the child s1 fits in front of it and leaves reOf rm, which has the class of the trail *)
Lemma last_gap rz m : TrG P h c cr rz -> 1 <= m < length rz ->
  let rm := nth m rz 0%Z in let la := last (firstn m rz) 0%Z in
  (1021 * vv cr la <= 255 * (AP P + 1) + cr)%Z ->
  let s1 := exS P (Z.to_N (reOf cr la)) in let G := Z.to_N (KR P - 3 * rm) in
  (s1 <= 2 * LpN (S P))%N /\ (bOf (S P) s1 <= G)%N /\ Z.of_N (G - bOf (S P) s1) = reOf cr rm /\ (reOf cr rm mod mZ h = c)%Z.
Proof using HL HW Hres HP0 Hcr0.
  intros HT Hm rm la Hcap s1 G. set (re := reOf cr la) in *. pose proof HT as (Hcls & Hrng & Hgeo & _).
  pose proof (split_nth 0%Z rz m ltac:(lia)) as Erz. fold rm in Erz.
  assert (Hrm : RangeZ P rm) by (rewrite Erz in Hrng; apply Forall_app in Hrng as [_ Hr]; exact (Forall_inv Hr)).
  assert (Hrmc : (rm mod mZ h = c)%Z) by (rewrite Erz in Hcls; apply Forall_app in Hcls as [_ Hr]; exact (Forall_inv Hr)).
  pose proof (gap_big P rm HP HL Hrm) as Hgb. pose proof (re_at cr rz m Hgeo Hm) as Ere. fold la rm re in Ere.
  assert (Hrm0 : (0 <= rm)%Z) by (destruct Hrm as [Hlo _]; lia).
  assert (Hnep : firstn m rz <> []) by (apply firstn_ne; [lia|]; intro E; rewrite E in Hm; cbn in Hm; lia).
  destruct (re_class_range P h c cr (firstn m rz) HP ltac:(apply TrG_firstn; exact HT) Hnep Hres Hcap) as [Hcl Hrg]. fold la re in Hcl, Hrg.
  assert (Hre0 : (0 <= re)%Z) by (clear - Ere Hrm0 Hcr0; lia).
  assert (HLd : LandP P (Z.to_N re)) by (apply (Wok_land P h c (Z.to_N re) HW); rewrite Z2N.id by exact Hre0; assumption).
  destruct (lin3e15_inst.e9_child P HP (Z.to_N re) HLd) as (Hs1 & _ & _ & HbO & _). rewrite Z2N.id in HbO by exact Hre0. fold s1 in Hs1, HbO.
  assert (Erv : reOf cr rm = (4 * re - 3 * rm)%Z) by (rewrite reOf_val, Ere; ring).
  split; [exact Hs1|]. split; [unfold G; clear - HbO Hgb Hre0 Hrm0 Ere Hcr0; lia|]. split; [unfold G; rewrite Erv; clear - HbO Hgb Hre0 Hrm0 Ere Hcr0; lia|].
  pose proof (mZ_pos h) as Hmz. rewrite Erv. pose proof (Z.div_mod re (mZ h) ltac:(clear - Hmz; lia)) as D1. rewrite Hcl in D1.
  pose proof (Z.div_mod rm (mZ h) ltac:(clear - Hmz; lia)) as D2. rewrite Hrmc in D2.
  replace (4 * re - 3 * rm)%Z with (c + (4 * (re / mZ h) - 3 * (rm / mZ h)) * mZ h)%Z by (clear - D1 D2; lia).
  rewrite Z.mod_add by (clear - Hmz; lia). rewrite <- Hcl. apply Z.mod_mod. clear - Hmz; lia.
Qed.
(* what the run does with the last gap rm is a premise; e33_trunc takes it from End24 *)
Theorem e33_run k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R cf (m : nat) Bs2 a Rr Gx' R' :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvT xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  1 <= m < length rz ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let re := reOf cr (last rzp 0%Z) in
  let s1 := exS P (Z.to_N re) in
  let n1 := exN P (Z.to_N re) in
  let R1 := trailRuns (gapsOf P (skipn (S m) rz) ++ [Gx]) R in
  ge2 Bs2 -> (2 <= a)%N ->
  (forall l0 Bs, ge2 Bs ->
    Arr l0 Bs P s1 n1 (Z.to_N (KR P - 3 * rm)) (den R1 0inf) -[tm]->+ Walk l0 (Bs2 ++ (6 + 3 * s1 + n1)%N :: Bs) a Rr) ->
  gapsR Bs2 ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) = [S0]^^(N.to_nat Gx') *> den R' 0inf ->
  exists cf', cf -[tm]->+ cf' /\ InvT x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [re]) Gx' R' lb cf' /\
    re = (256 * rm + cr)%Z /\ (Z.of_N (6 + 3 * s1 + n1) = KR P + 6 - 3 * re)%Z /\
    (Z.of_N (bOf (S P) s1) = KR P - 4 * re)%Z /\ (s1 <= 2 * LpN (S P))%N.
Proof.
  intros (Ca & Cb & Erb & Era & Ex0 & Hq0 & Hq5 & HWn & _) (X0 & HS & HX0 & Hne & HT & E30 & EL30) Hm rzp rm Hcap
    re s1 n1 R1 HBs2 Ha HRun EG'.
  pose proof (split_nth 0%Z rz m ltac:(lia)) as Erz. fold rzp rm in Erz.
  pose proof HT as (_ & Hrng & Hgeo & _).
  assert (Hrm : RangeZ P rm).
  { rewrite Erz in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  assert (Hsk : Forall (RangeZ P) (skipn (S m) rz)).
  { rewrite Erz in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv_tail Hr). }
  destruct (fB_big rm Hrm) as [Hf1 Hf2].
  assert (Hge : ge2 (map (fB P0) (skipn (S m) rz))).
  { apply Forall_map. eapply Forall_impl; [|exact Hsk]. intros r Hr. cbv beta. destruct (fB_big r Hr). clear - H;lia. }
  assert (Egs : map (fun Y => (Y - 2)%N) (map (fB P0) (skipn (S m) rz)) = gapsOf P (skipn (S m) rz)) by apply gaps_blk.
  assert (HSp : St26 P0 (resL (resL lb nb Wb) na Wa) X0 (map (fB P0) rzp) (fB P0 rm - 2) None None [] R1 cf).
  { unfold R1. rewrite <- Egs. apply StT_prefix; [lia|exact Hge|].
    rewrite Erz, map_app in HS. exact HS. }
  assert (Hnep : rzp <> []) by (apply firstn_ne; [(clear - Hm;lia)|exact Hne]).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (E30p : (30 * hd 0%Z rzp = R30 P0 c1 kp kc (debc P0) xm)%Z) by (unfold rzp; rewrite hd_firstn by lia; exact E30).
  destruct (e26_front P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb Hcr0 k0 j Wa rhoa na Wb rhob nb lb rzp X0
              (map (fB P0) rzp) xm x0 (fB P0 rm - 2) None None [] R1 cf Ca Cb Erb Era Ex0 Hq0 Hq5 HWn HSp HX0
              (gaps_blk P rzp) Hnep HTp E30p EL30 ltac:(clear - HP0 Hf1 Hf2 Hres P rm;lia) Hcap)
    as (Ball & X0' & Run & HBall & ErevB & HX0' & EL30' & HT' & HTall & Hlen & E30' & Hs1 & HU & HbO & Hre0).
  fold P in Run, ErevB, HT', HTall, Hs1, HU, HbO. fold re in Run, HTall, Hs1, HU, HbO, Hre0. fold s1 n1 in Run, Hs1, HU, HbO.
  change (den (runsA P None (runsB P None (runsZ (Pnx P) [] R1))) 0inf) with (den R1 0inf) in Run.
  assert (EGm : (fB P0 rm - 2 - 4)%N = Z.to_N (KR P - 3 * rm)).
  { rewrite Hf2. pose proof (gap_big P rm HP HL Hrm). clear - H HP0 Hf1 Hres P rm;lia. }
  rewrite EGm in Run.
  pose proof (HRun lb Ball HBall) as Run3.
  assert (EBall : Ball = rev (X0' :: map (fB P0) (rzNext P0 cr rzp)))
    by (apply (f_equal (@rev N)) in ErevB; rewrite rev_involutive in ErevB; exact ErevB).
  assert (Hne' : rzNext P0 cr rzp <> []).
  { intro E. rewrite E in Hlen. destruct rzp; [congruence|discriminate]. }
  exists (Walk lb (Bs2 ++ (6 + 3 * s1 + n1)%N :: Ball) a Rr).
  split; [eapply progress_trans; [exact Run|exact Run3]|].
  split; [|split; [exact (re_at cr rz m Hgeo Hm)|split; [exact HU|split; [exact HbO|exact Hs1]]]].
  exists X0'. split.
  { exists Bs2, a, Rr. split; [exact HBs2|]. split; [exact Ha|]. split.
    - f_equal. f_equal. rewrite map_app. cbn [map rev]. rewrite rev_app_distr. cbn [rev app]. rewrite EBall. cbn [rev].
      f_equal. unfold fB. fold P. rewrite <- HU, N2Z.id. reflexivity.
    - exact EG'. }
  split; [exact HX0'|]. split; [intro E; apply app_eq_nil in E as [_ E]; discriminate|].
  split; [exact HTall|]. split; [|exact EL30'].
  destruct (rzNext P0 cr rzp) as [|r0 t]; [congruence|exact E30'].
Qed.
Theorem e33_trunc k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R cf (m : nat) Bs2 a Rr Gx' R' :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvT xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  1 <= m < length rz ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let re := reOf cr (last rzp 0%Z) in
  let s1 := exS P (Z.to_N re) in
  let n1 := exN P (Z.to_N re) in
  let R1 := trailRuns (gapsOf P (skipn (S m) rz) ++ [Gx]) R in
  (forall Bs, End24 Bs P s1 n1 (Z.to_N (KR P - 3 * rm)) (den R1 0inf) (Bs2 ++ (6 + 3 * s1 + n1)%N :: Bs) a Rr) ->
  gapsR Bs2 ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) = [S0]^^(N.to_nat Gx') *> den R' 0inf ->
  exists cf', cf -[tm]->+ cf' /\ InvT x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [re]) Gx' R' lb cf' /\
    re = (256 * rm + cr)%Z /\ (Z.of_N (6 + 3 * s1 + n1) = KR P + 6 - 3 * re)%Z /\
    (Z.of_N (bOf (S P) s1) = KR P - 4 * re)%Z /\ (s1 <= 2 * LpN (S P))%N.
Proof.
  intros HR HI Hm rzp rm Hcap re s1 n1 R1 HEnd EG'.
  destruct (end24_run lb [] _ _ _ _ _ _ _ _ (HEnd []) (Forall_nil _)) as (_ & HB & Ha). apply Forall_app in HB.
  exact (e33_run _ _ _ _ _ _ _ _ lb _ _ _ _ _ _ _ _ _ _ _ _ HR HI Hm Hcap (proj1 HB) Ha
    (fun l0 Bs H => proj1 (end24_run l0 Bs _ _ _ _ _ _ _ _ (HEnd Bs) H)) EG').
Qed.
Theorem e33_place k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R cf (m : nat) :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvT xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  1 <= m < length rz ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  (UK <= reOf cr rm)%Z ->
  exists cf', cf -[tm]->+ cf' /\
    InvT x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [reOf cr (last rzp 0%Z)]) (6 * lin3e0_fastphi.LpF P)%N
      (runsA P (Some (Z.to_N (reOf cr rm - UK))) (trailRuns (gapsOf P (skipn (S m) rz) ++ [Gx]) R)) lb cf'.
Proof.
  intros HR HI Hm rzp rm Hcap Hpl.
  set (re := reOf cr (last rzp 0%Z)). set (s1 := exS P (Z.to_N re)). set (n1 := exN P (Z.to_N re)).
  set (R1 := trailRuns (gapsOf P (skipn (S m) rz) ++ [Gx]) R).
  pose proof HI as (_ & _ & _ & _ & HT & _ & _). pose proof (last_gap rz m HT Hm Hcap) as Xg. cbv zeta in Xg.
  fold rzp rm in Xg. fold re in Xg. fold s1 in Xg. destruct Xg as (Hs1 & Hb & EG & _).
  assert (EPl : placeB P s1 (Z.to_N (KR P - 3 * rm)) = Some (Z.to_N (reOf cr rm - UK))).
  { unfold placeB. rewrite (proj2 (N.leb_le _ _) Hs1), (proj2 (N.leb_le _ _) Hb). cbn [andb]. cbv zeta. rewrite EG.
    replace (reOf cr rm - lin3d25_window.UoN P - lin3s6_kd.KdC P)%Z with (reOf cr rm - UK)%Z by (unfold UK; ring).
    rewrite (proj2 (Z.leb_le 0 (reOf cr rm - UK)) ltac:(clear - Hpl; lia)). reflexivity. }
  destruct (e33_trunc k0 j Wa rhoa na Wb rhob nb lb xm x0 rz Gx R cf m [] (N.of_nat (6 * Lp P + 2))
              (trRuns (dtr P) (endRuns (Z.to_N (reOf cr rm - UK)) R1)) (6 * lin3e0_fastphi.LpF P)%N
              (runsA P (Some (Z.to_N (reOf cr rm - UK))) R1) HR HI Hm Hcap) as (cf' & Run & HI' & _).
  - intro Bs. cbn [app]. fold rzp re s1 n1 rm R1. exact (E_place Bs P s1 n1 _ _ R1 HP EPl).
  - cbn [gapsR]. unfold runsA. rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (6 * N.of_nat (Lp P))) by (clear; lia).
    reflexivity.
  - exists cf'. split; [exact Run|exact HI'].
Qed.
Variables K UKv APv : Z.
Variable L6 : N.
Hypothesis HK : K = KR P.
Hypothesis EUK : UKv = UK.
Hypothesis EAP : APv = AP P.
Hypothesis EL6 : L6 = (6 * lin3e0_fastphi.LpF P)%N.
Definition stT : Type := (list Z * N * list (N * list N))%type.
Definition nxtT (m : nat) (st : stT) : stT :=
  let '(rz, Gx, objs) := st in
  (nextRs K cr (firstn m rz) true, L6,
   (Z.to_N (reOf cr (nth m rz 0%Z) - UKv), map (fun r => Z.to_N (K + 4 - 3 * r)) (skipn (S m) rz) ++ [Gx]) :: objs).
Definition okT (m : nat) (st : stT) : bool :=
  let '(rz, Gx, objs) := st in
  ((1 <=? m) && (m <? length rz) && (1021 * vv cr (last (firstn m rz) 0%Z) <=? 255 * (APv + 1) + cr)%Z &&
   (UKv <=? reOf cr (nth m rz 0%Z))%Z)%bool.
Definition InvS (xm x0 : Z) (st : stT) (R : list run) (l : side) (cf : Q * tape) : Prop :=
  let '(rz, Gx, objs) := st in InvT xm x0 rz Gx (runsT P objs R) l cf.
Theorem e33_step k0 j Wa rhoa na Wb rhob nb lb xm x0 st R cf m :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvS xm x0 st R (resL (resL lb nb Wb) na Wa) cf -> okT m st = true ->
  exists cf', cf -[tm]->+ cf' /\ InvS x0 (Z.of_nat rhoa) (nxtT m st) R lb cf'.
Proof.
  destruct st as [[rz Gx] objs]. intros HR HI HO. unfold okT in HO.
  apply andb_prop in HO as [HO H4]. apply andb_prop in HO as [HO H3]. apply andb_prop in HO as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. apply Z.leb_le in H3, H4. rewrite EAP in H3. rewrite EUK in H4.
  unfold InvS in HI.
  destruct (e33_place k0 j Wa rhoa na Wb rhob nb lb xm x0 rz Gx (runsT P objs R) cf m HR HI (conj H1 H2) H3 H4)
    as (cf' & Run & HI').
  exists cf'. split; [exact Run|]. unfold nxtT, InvS. cbn [runsT].
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  assert (HTp : TrG P h c cr (firstn m rz)) by (apply TrG_firstn; exact HT).
  rewrite HK. unfold P in HTp |- *. rewrite (nextRs_eq P0 h c cr (firstn m rz) true HL HTp).
  rewrite EUK, EL6. exact HI'.
Qed.
End Trunc.
End lin3e33_trunc.

Module lin3e108_l1.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e16_child lin3e19_cert lin3e16_turn lin3e13_turn lin3e9_unit lin3e9_inv lin3e12_place lin3e18_geo lin3e20_zone
 lin3e26_step Znumtheory Zpow_facts lin3e11_inv lin3e33_trunc lin3b2_rle lin3e12_ret lin3e24_end lin3e24_law lin3e108_end.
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
Definition fallGs (K jj : nat) (t : N) (bs : list N) (Lf : nat) : list N :=
  map (fun b => (b - 2)%N) (rev (frB K jj)) ++ (t - 2)%N :: map (fun b => (b - 2)%N) (rev bs) ++ [N.of_nat (6 * Lp Lf)].
Definition fallRuns (K jj : nat) (t : N) (bs : list N) (Lf : nat) (g : N) (Hr : list N) (R1 : list run) : list run :=
  trailRuns (fallGs K jj t bs Lf) (trRuns (dtr Lf) (endRuns g (trailRuns Hr R1))).
Lemma newGs_fall bs K jj t Lf :
  newGs (bs ++ t :: frB K (S jj)) (N.of_nat (6 * Lp Lf + 2)) = (N.of_nat (6 * Lp (K + S jj) + 2), fallGs K jj t bs Lf).
Proof.
  rewrite newGs_gen. rewrite (frB_S K jj). unfold fallGs. f_equal.
  - replace (bs ++ t :: frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)])
      with ((bs ++ t :: frB K jj) ++ [N.of_nat (6 * Lp (K + S jj) + 2)]) by (rewrite <- app_assoc; reflexivity).
    apply last_last.
  - replace (N.of_nat (6 * Lp Lf + 2) :: bs ++ t :: frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)])
      with ([N.of_nat (6 * Lp Lf + 2)] ++ bs ++ [t] ++ frB K jj ++ [N.of_nat (6 * Lp (K + S jj) + 2)]) by reflexivity.
    rewrite !rev_app_distr. cbn [rev app map tl]. rewrite <- !app_assoc. rewrite !map_app. cbn [map app].
    repeat (f_equal; try lia).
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
(* The last gap in front of a trail whose next gap is H: down to the marker K, across H, and then what the last premise says. The first token dies at K; behind it stand
   the blocks bs and the dead train of Lf markers. *)
Theorem e33_climb k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R cf (m K jj : nat) H X bs Lf Rr :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvTv xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  (1 <= m)%nat -> (S m <= length rz)%nat -> (1 <= K)%nat -> (h <= K)%nat -> P = (K + S jj)%nat ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  den (trailRuns (lin3e11_inv.gapsOf P (skipn (S m) rz) ++ [Gx]) R) 0inf = trailR [H] X ->
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let d := (UKg P - reOf cr rm)%Z in
  RangeZ K (UKg K - d) -> (4096 <= H)%N ->
  (forall s' n' Bs, (s' <= 2 * LpN (S K))%N -> 0 <= d <= UKg K -> Z.of_N (bOf (S K) s') = 8 + 4 * d - UKg K ->
    End24 Bs K s' n' (H - 4) X (bs ++ (6 + 3 * s' + n')%N :: Bs) (N.of_nat (6 * Lp Lf + 2)) Rr) ->
  exists cf', cf -[tm]->+ cf' /\
    InvTv x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [reOf cr (last rzp 0%Z)]) (N.of_nat (6 * Lp P))
      (trailRuns (fallGs K jj (Z.to_N (3 * d + 14)) bs Lf) Rr) lb cf'.
Proof.
  intros HR HI Hm1 Hm2 HK HhK EP rzp rm ER1 Hcap d HRg HH HE.
  set (re := reOf cr (last rzp 0%Z)). set (s1 := exS P (Z.to_N re)). set (n1 := exN P (Z.to_N re)). set (G := Z.to_N (KR P - 3 * rm)).
  pose proof HI as (_ & _ & _ & _ & HT & _ & _). assert (Hm : (1 <= m < length rz)%nat) by lia.
  pose proof (last_gap P0 h c HL HW cr Hres HP0 Hcr0 rz m HT Hm Hcap) as Xg. cbv zeta in Xg. fold P in Xg. fold rzp rm in Xg. fold re in Xg. fold s1 G in Xg.
  destruct Xg as (Hs1 & Hb & EG & Hrho).
  assert (HLK : LandP K (Z.to_N (UKg K - d))).
  { replace (UKg K - d) with (reOf cr rm - UKg P + UKg K) by (unfold d; ring).
    apply (land_down P K h c (reOf cr rm) HK HW HhK ltac:(clear - EP; lia) Hrho).
    replace (reOf cr rm - UKg P + UKg K) with (UKg K - d) by (unfold d; ring). exact HRg. }
  assert (Hd0 : 0 <= UKg K - d) by (destruct HRg as [Hl0 _]; clear - Hl0; lia).
  destruct (cross_e9 K H d HK HLK Hd0 HH) as (s' & n' & U & Hs' & Hd & Et & Eb).
  assert (Et' : Z.to_N (3 * d + 14) = (6 + 3 * s' + n')%N) by (rewrite <- Et; apply N2Z.id). rewrite Et'.
  destruct (e33_trunc P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb Hcr0 k0 j Wa rhoa na Wb rhob nb lb xm x0 rz Gx R cf m
              (bs ++ (6 + 3 * s' + n')%N :: frB K (S jj)) (N.of_nat (6 * Lp Lf + 2)) Rr (N.of_nat (6 * Lp P))
              (trailRuns (fallGs K jj (6 + 3 * s' + n')%N bs Lf) Rr) HR HI Hm Hcap) as (cf' & Run & HI' & _).
  - intro Bs. pose proof (climb K H (H - 4)%N s' n' X bs _ Rr d HK Hd0 U (fun Bs' => HE s' n' Bs' Hs' ltac:(clear - Hd Hd0; lia) Eb) (S jj) Bs s1 n1 G) as C.
    rewrite <- EP in C. specialize (C Hs1 Hb ltac:(rewrite EG; unfold d; ring)). rewrite <- app_assoc. cbn [app].
    exact (eq_ind_r (fun v => End24 Bs P s1 n1 G v (bs ++ (6 + 3 * s' + n')%N :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) _ Rr) C ER1).
  - rewrite gapsR_new, trailRuns_den, newGs_fall. cbn [fst snd]. rewrite <- EP.
    replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (N.of_nat (6 * Lp P))) by (clear; lia). reflexivity.
  - exists cf'. split; [exact Run|exact HI'].
Qed.
End Lean33.
End lin3e108_l1.

Module lin3e103_asc.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3s3_ret lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e30_carry.
Local Close Scope Z_scope.
Lemma Walk_ls l0 A B a Rr : Walk (ls l0 (btoks B)) A a Rr = Walk l0 (A ++ B) a Rr.
Proof. unfold Walk. rewrite btoks_app, ls_app3. reflexivity. Qed.
Definition AscWR (P : nat) (s n G : N) (z : list lev) (Rt : list run) (X1 : N) (z' : list lev) (Rt' : list run) : Prop :=
  forall l0, WalkResult l0 P s n G z Rt X1 z' Rt'.
Definition AscW (P : nat) (X r : Z) (G : N) (z : list lev) (Rt : list run) (X1 : N) (z' : list lev) (Rt' : list run) : Prop :=
  forall s n, (s <= 2 * LpN (S P))%N -> Z.of_N (6 + 3 * s + n) = X -> Z.of_N G = (r + Z.of_N (bOf (S P) s))%Z ->
  AscWR P s n G z Rt X1 z' Rt'.
Lemma ascR_WR P s n G z X1 z' : AscR P s n G z X1 z' -> forall Rt, AscWR P s n G z Rt X1 z' Rt.
Proof. intros H Rt l0. exact (H Rt l0). Qed.
Theorem ascV_W P X r z X1 z' : AscV P X r z X1 z' -> forall G Rt, AscW P X r G z Rt X1 z' Rt.
Proof. intros H G Rt s n Hs EX EG. apply ascR_WR. exact (H s n G Hs EX EG). Qed.
End lin3e103_asc.

Module lin3e108_tow.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e20_asc lin3e20_zone Znumtheory Zpow_facts lin3e30_lv2
 lin3b2_rle lin3e12_ret lin3e24_end lin3e24_law lin3e24_coord lin3e108_end lin3e108_l1 lin3e15_ucls lin3e15_cross lin3e40_cross lin3e103_asc.
Local Open Scope Z_scope.
Lemma tl_app108 {A} (a b : list A) : a <> [] -> tl (a ++ b) = tl a ++ b.
Proof. destruct a; [contradiction|reflexivity]. Qed.
Lemma last_app108 {A} (a b : list A) d : b <> [] -> last (a ++ b) d = last b d.
Proof.
  intro Hb. induction a as [|x a IH]; [reflexivity|]. cbn [app]. destruct (a ++ b) as [|y l] eqn:E.
  - destruct a; [cbn in E; contradiction|discriminate].
  - exact IH.
Qed.
Theorem lean_endG clK K j Bs s n G H g t Rt : uOK clK = true -> URun clK -> (ue clK <= 4096)%N -> (1 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  LandG clK K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Z.of_N g = Z.of_N H - 4 * d - 12 -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (den Rt 0inf))
        (t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp K + 2)) (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros Hok Hrun He HK Hs Hb d (u & hb & HL) Hd HH Hg Ht.
  pose proof (fun s0 n0 G0 l0 rr => eG_unit_w clK Hok Hrun K HK s0 n0 G0 H l0 rr u hb) as Un. cbv zeta in Un.
  destruct (Un 0%N 2%N (Z.to_N (UKg K - d) + bOf (S K) 0)%N 0inf 0inf ltac:(clear;lia) ltac:(clear;lia) ltac:(rewrite N.add_sub; exact HL) HH)
    as (Hs' & Hn' & EU & ER & _). rewrite N.add_sub, Z2N.id in EU, ER by exact Hd.
  pose proof (KR_UKg K HK) as EKR. pose proof (KR_KU K HK) as EKU. set (s' := exSG clK K u hb) in *. set (n' := exNG clK K u hb) in *.
  assert (EPl : placeB K s' (H - ue clK) = Some g) by (apply (place_at K s' _ g Hs'); clear - ER EU Hn' EKR EKU HH He Hg Hd; lia).
  replace t with (6 + 3 * s' + n')%N by (clear - EU EKR EKU Ht; lia).
  refine (climb K H (H - ue clK)%N s' n' (den Rt 0inf) [] _ _ d HK Hd _ (fun Bs' => E_place Bs' K s' n' _ g Rt HK EPl) (S j) Bs s n G Hs Hb _);
    [|unfold d; ring].
  intros s0 n0 G0 Hs0 Hb0 E0. apply (crosses_one K s0 n0 G0 H s' n' _ Hs'). intros l0 rr.
  assert (Er : (G0 - bOf (S K) s0)%N = Z.to_N (UKg K - d)) by (rewrite <- E0; symmetry; apply N2Z.id). rewrite <- Er in HL.
  exact (proj2 (proj2 (proj2 (proj2 (Un s0 n0 G0 l0 rr Hs0 Hb0 HL HH))))).
Qed.
Theorem ascW_lean cl clK P K jj X r G Gs1 H Gs2 oa ob z Rt :
  uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> uOK clK = true -> URun clK -> (ue clK <= 4096)%N ->
  (1 <= K)%nat -> P = (K + S jj)%nat -> CrossG cl P r Gs1 ->
  let re := rAt (KR P) r (map gz Gs1) in
  let d := UKg P - re in
  0 <= re -> LandG clK K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N -> 0 <= Z.of_N H - 4 * d - 12 -> 0 <= 3 * d + 14 ->
  AscW P X r G ((Gs1 ++ H :: Gs2, oa, ob) :: z) Rt (Z.to_N X)
       [(map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs1))) ++ [(6 * lin3e0_fastphi.LpF P)%N], None, None)]
       (leanRuns K jj (Z.to_N (3 * d + 14)) (Z.to_N (Z.of_N H - 4 * d - 12))
          (trailRuns Gs2 (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt))))).
Proof.
  intros Hok Hrun He HokK HrunK HeK HK EP HCZ re d Hre HL Hd HH Hg Ht s n Hs EX EG l0.
  assert (HP : (1 <= P)%nat) by lia.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  destruct (crossU_run cl P Hok Hrun He HP Gs1 s n G Hs HCZ) as (Bs & s1 & n1 & HX & ERe & EBl).
  pose proof HX as (HB & Hs1 & RunX). set (Ge := geOf cl G Gs1) in *.
  rewrite Er in ERe, EBl. fold re in ERe.
  set (Rt2 := trailRuns Gs2 (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))).
  set (g := Z.to_N (Z.of_N H - 4 * d - 12)). set (t := Z.to_N (3 * d + 14)).
  assert (Hb : (bOf (S P) s1 <= Ge)%N) by (clear - ERe Hre; lia).
  assert (Ed : UKg P - Z.of_N (Ge - bOf (S P) s1) = d) by (unfold d; clear - ERe Hre; lia).
  pose proof (lean_endG clK K jj Bs s1 n1 Ge H g t Rt2 HokK HrunK HeK HK) as HE.
  rewrite <- EP in HE. cbv zeta in HE. rewrite Ed in HE.
  specialize (HE Hs1 Hb HL Hd HH ltac:(unfold g; rewrite Z2N.id by exact Hg; reflexivity) ltac:(unfold t; rewrite Z2N.id by exact Ht; reflexivity)).
  destruct (end24_run l0 _ _ _ _ _ _ _ _ _ HE HB) as (Run & HB' & Ha).
  exists (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs), (N.of_nat (6 * Lp K + 2)), (trRuns (dtr K) (endRuns g Rt2)).
  split; [|split; [exact HB'|split; [exact Ha|]]].
  - eapply evstep_progress_trans; [|exact Run].
    unfold Arr, denZ. cbn [runsZ btoks flat_map]. fold Rt2.
    change (trailRuns (Gs1 ++ H :: Gs2) (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))) with (trailRuns (Gs1 ++ H :: Gs2) (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))).
    rewrite trailRuns_den, trailR_app. cbn [trailR]. rewrite <- trailRuns_den. fold Rt2.
    exact (RunX l0 _).
  - rewrite gapsR_new, newGs_gen. cbn [fst snd].
    unfold denZ. cbn [runsZ runsA runsB]. rewrite !trailRuns_den.
    assert (EL : last (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) (N.of_nat (6 * Lp K + 2)) = Z.to_N X /\
                 tl (map (fun b => (b - 2)%N) (rev (N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs))) =
                 (map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs1))) ++ [(6 * lin3e0_fastphi.LpF P)%N]) ++ leanGs K jj t).
    { rewrite EX in EBl.
      destruct (newGs_vals Bs (6 + 3 * s1 + n1)%N _ _ EBl) as [F1 F2]. rewrite newGs_gen in F1, F2. cbn [fst snd] in F1, F2.
      split.
      - change (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) with ((t :: frB K (S jj)) ++ (6 + 3 * s1 + n1)%N :: Bs).
        rewrite last_app108 by discriminate. rewrite last_cons108, <- F1, N2Z.id. reflexivity.
      - change (N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs)
          with ([N.of_nat (6 * Lp K + 2); t] ++ frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs).
        rewrite !rev_app_distr. rewrite map_app, map_app.
        assert (Hne : map (fun b : N => (b - 2)%N) (rev ((6 + 3 * s1 + n1)%N :: Bs)) <> []).
        { intro E. apply (f_equal (@length N)) in E. rewrite length_map, length_rev in E. discriminate E. }
        rewrite tl_app108.
        2:{ intro E. apply app_eq_nil in E. exact (Hne (proj1 E)). }
        rewrite tl_app108 by exact Hne. rewrite F2.
        rewrite map_map. unfold leanGs. rewrite frB_S, rev_app_distr. cbn [rev app map].
        rewrite <- !app_assoc. cbn [app]. f_equal; [apply map_ext; intro x; f_equal; lia|].
        f_equal; [rewrite <- EP, lin3e0_fastphi.LpF_eq, LpN_eq; lia|]. f_equal. f_equal. f_equal. lia. }
    destruct EL as [E1 E2]. rewrite E1, E2. unfold leanRuns. rewrite trailR_app, trailRuns_den. reflexivity.
Qed.
Lemma WokG_down cl P K h c c' : WokG (AP P) cl P h c = true -> (h <= K)%nat -> (K <= P)%nat -> c' mod 4 = Z.of_N (ub cl) ->
  (AP K + uD cl - (c' - c' mod 4)) mod mZ h = (AP P + uD cl - (c - c mod 4)) mod mZ h -> WokG (AP K) cl K h c' = true.
Proof.
  unfold WokG. cbv zeta. intros H HhK HKP Hc' E. rewrite E.
  set (Ym := Z.to_N ((AP P + uD cl - (c - c mod 4)) mod mZ h)) in *. set (om := lowW Ym h) in *.
  set (k := (h - length (uvi cl))%nat) in *.
  apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite H3, H4, (proj2 (Nat.leb_le h K) HhK), (proj2 (Z.eqb_eq _ _) Hc'). cbn [andb].
  destruct (okGS (firstn k om ++ uvi cl)) as [[l1 s1]|]; [|discriminate].
  destruct (okGS (firstn k om ++ uvo cl)) as [[l2 s2]|]; [|discriminate].
  apply andb_prop in H5 as [A B]. apply N.leb_le in A, B. apply andb_true_intro. split; apply N.leb_le; (first [clear - A HKP B;lia | clear - A E HKP; lia | clear - B E HKP; lia | lia]).
Qed.
Theorem landG_down cl P K h c (rho : Z) : (1 <= K)%nat -> WokG (AP P) cl P h c = true -> (h <= K)%nat -> (K <= P)%nat ->
  rho mod mZ h = c -> RangeZG cl K (rho - UKg P + UKg K) -> LandG cl K (Z.to_N (rho - UKg P + UKg K)).
Proof.
  intros HK HW HhK HKP Hres HR.
  set (rK := rho - UKg P + UKg K) in *.
  assert (HrK : 0 <= rK) by (destruct HR as [Hlo _]; lia).
  assert (Hc4 : c mod 4 = Z.of_N (ub cl)).
  { unfold WokG in HW. cbv zeta in HW. apply andb_prop in HW as [HW _]. apply andb_prop in HW as [HW _]. apply andb_prop in HW as [HW _].
    apply andb_prop in HW as [_ HW]. apply Z.eqb_eq in HW. exact HW. }
  pose proof (mZ_pos h) as Hm.
  destruct (Uout_mod4 P) as [u1 E1]. destruct (Kd_mod4 P) as [k1 F1]. destruct (Uout_mod4 K) as [u2 E2]. destruct (Kd_mod4 K) as [k2 F2].
  assert (Hr4 : rK mod 4 = Z.of_N (ub cl)).
  { unfold rK, UKg. rewrite E1, F1, E2, F2. replace (rho - (4 * u1 + 4 * k1) + (4 * u2 + 4 * k2)) with (rho + (u2 + k2 - u1 - k1) * 4) by lia.
    rewrite Z.mod_add by lia. rewrite <- (mod_mZ_4 h), Hres. exact Hc4. }
  apply (WokG_land cl K h (rK mod mZ h) (Z.to_N rK)).
  - apply (WokG_down cl P K h c (rK mod mZ h) HW HhK HKP).
    + rewrite mod_mZ_4. exact Hr4.
    + assert (HPK : (1 <= P)%nat) by lia.
      pose proof (AP_UKg K HK) as A1. pose proof (AP_UKg P HPK) as A2.
      destruct (LpN_diff K (P - K)) as [q Eq]. replace (K + (P - K))%nat with P in Eq by (clear - HK HKP Hm;lia).
      assert (Ed : exists q', 4 ^ Z.of_nat (S K) = q' * mZ h).
      { exists (4 ^ Z.of_nat (K - h)). unfold mZ. rewrite <- Z.pow_add_r by (clear - HK Hm;lia). f_equal. lia. }
      destruct Ed as [q' Eq'].
      rewrite mod_mZ_4, Hr4, Hc4.
      assert (X : forall a b, (a - (b mod mZ h - Z.of_N (ub cl))) mod mZ h = (a - (b - Z.of_N (ub cl))) mod mZ h).
      { intros a b. rewrite (Z.mod_eq b (mZ h)) by lia.
        replace (a - (b - mZ h * (b / mZ h) - Z.of_N (ub cl))) with (a - (b - Z.of_N (ub cl)) + (b / mZ h) * mZ h) by lia. apply Z.mod_add. lia. }
      rewrite X, <- Hres, X.
      replace (AP K + uD cl - (rK - Z.of_N (ub cl))) with (AP P + uD cl - (rho - Z.of_N (ub cl)) + (2 * q * q') * mZ h) by (unfold rK; lia).
      apply Z.mod_add. lia.
  - rewrite Z2N.id by exact HrK. reflexivity.
  - rewrite Z2N.id by exact HrK. exact HR.
Qed.
End lin3e108_tow.
