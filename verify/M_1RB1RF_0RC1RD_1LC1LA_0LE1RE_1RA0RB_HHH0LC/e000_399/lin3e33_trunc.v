From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d25_window lin3e0_fastphi lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e20_asc lin3e20_zone lin3e26_step lin3e26_chk lin3e24_end lin3e32_scal.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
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
  intros (Ca & Cb & Erb & Era & Ex0 & Hq0 & Hq5 & HWn & _) (X0 & HS & HX0 & Hne & HT & E30 & EL30) Hm rzp rm Hcap
    re s1 n1 R1 HEnd EG'.
  pose proof (split_nth 0%Z rz m ltac:(lia)) as Erz. fold rzp rm in Erz.
  pose proof HT as (_ & Hrng & Hgeo & _).
  assert (Hrm : RangeZ P rm).
  { rewrite Erz in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  assert (Hsk : Forall (RangeZ P) (skipn (S m) rz)).
  { rewrite Erz in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv_tail Hr). }
  destruct (fB_big rm Hrm) as [Hf1 Hf2].
  assert (Hge : ge2 (map (fB P0) (skipn (S m) rz))).
  { apply Forall_map. eapply Forall_impl; [|exact Hsk]. intros r Hr. cbv beta. destruct (fB_big r Hr). lia. }
  assert (Egs : map (fun Y => (Y - 2)%N) (map (fB P0) (skipn (S m) rz)) = gapsOf P (skipn (S m) rz)) by apply gaps_blk.
  assert (HSp : St26 P0 (resL (resL lb nb Wb) na Wa) X0 (map (fB P0) rzp) (fB P0 rm - 2) None None [] R1 cf).
  { unfold R1. rewrite <- Egs. apply StT_prefix; [lia|exact Hge|].
    rewrite Erz, map_app in HS. exact HS. }
  assert (Hnep : rzp <> []) by (apply firstn_ne; [lia|exact Hne]).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (E30p : (30 * hd 0%Z rzp = R30 P0 c1 kp kc (debc P0) xm)%Z) by (unfold rzp; rewrite hd_firstn by lia; exact E30).
  destruct (e26_front P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb Hcr0 k0 j Wa rhoa na Wb rhob nb lb rzp X0
              (map (fB P0) rzp) xm x0 (fB P0 rm - 2) None None [] R1 cf Ca Cb Erb Era Ex0 Hq0 Hq5 HWn HSp HX0
              (gaps_blk P rzp) Hnep HTp E30p EL30 ltac:(lia) Hcap)
    as (Ball & X0' & Run & HBall & ErevB & HX0' & EL30' & HT' & HTall & Hlen & E30' & Hs1 & HU & HbO & Hre0).
  fold P in Run, ErevB, HT', HTall, Hs1, HU, HbO. fold re in Run, HTall, Hs1, HU, HbO, Hre0. fold s1 n1 in Run, Hs1, HU, HbO.
  change (den (runsA P None (runsB P None (runsZ (Pnx P) [] R1))) 0inf) with (den R1 0inf) in Run.
  assert (EGm : (fB P0 rm - 2 - 4)%N = Z.to_N (KR P - 3 * rm)).
  { rewrite Hf2. pose proof (gap_big P rm HP HL Hrm). lia. }
  rewrite EGm in Run.
  destruct (end24_run lb Ball P s1 n1 _ _ _ a Rr (HEnd Ball) HBall) as (Run3 & HB' & Ha).
  assert (EBall : Ball = rev (X0' :: map (fB P0) (rzNext P0 cr rzp)))
    by (apply (f_equal (@rev N)) in ErevB; rewrite rev_involutive in ErevB; exact ErevB).
  assert (Hne' : rzNext P0 cr rzp <> []).
  { intro E. rewrite E in Hlen. destruct rzp; [congruence|discriminate]. }
  exists (Walk lb (Bs2 ++ (6 + 3 * s1 + n1)%N :: Ball) a Rr).
  split; [eapply progress_trans; [exact Run|exact Run3]|].
  split; [|split; [exact (re_at cr rz m Hgeo Hm)|split; [exact HU|split; [exact HbO|exact Hs1]]]].
  exists X0'. split.
  { exists Bs2, a, Rr. split; [apply Forall_app in HB'; exact (proj1 HB')|]. split; [exact Ha|]. split.
    - f_equal. f_equal. rewrite map_app. cbn [map rev]. rewrite rev_app_distr. cbn [rev app]. rewrite EBall. cbn [rev].
      f_equal. unfold fB. fold P. rewrite <- HU, N2Z.id. reflexivity.
    - exact EG'. }
  split; [exact HX0'|]. split; [intro E; apply app_eq_nil in E as [_ E]; discriminate|].
  split; [exact HTall|]. split; [|exact EL30'].
  destruct (rzNext P0 cr rzp) as [|r0 t]; [congruence|exact E30'].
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
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  pose proof HT as (_ & Hrng & Hgeo & _).
  assert (Hrm : RangeZ P rm).
  { rewrite (split_nth 0%Z rz m ltac:(lia)) in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  pose proof (gap_big P rm HP HL Hrm) as Hgb.
  pose proof (re_at cr rz m Hgeo Hm) as Ere. fold rzp rm re in Ere.
  assert (Hrm0 : (0 <= rm)%Z) by (destruct Hrm as [Hlo _]; lia).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (Hnep : rzp <> []).
  { apply firstn_ne; [lia|]. intro E. rewrite E in Hm. cbn in Hm. lia. }
  destruct (re_class_range P h c cr rzp HP HTp Hnep Hres Hcap) as [Hcl Hrg]. fold re in Hcl, Hrg.
  assert (Hre0 : (0 <= re)%Z) by (destruct Hrg as [Hlo _]; lia).
  assert (HLd : LandP P (Z.to_N re)).
  { apply (Wok_land P h c (Z.to_N re) HW); rewrite Z2N.id by exact Hre0; assumption. }
  destruct (e9_child P HP (Z.to_N re) HLd) as (Hs1 & _ & _ & HbO & _).
  rewrite Z2N.id in HbO by exact Hre0. fold s1 in Hs1, HbO.
  assert (Erv : reOf cr rm = (4 * re - 3 * rm)%Z) by (rewrite reOf_val, Ere; ring).
  assert (EPl : placeB P s1 (Z.to_N (KR P - 3 * rm)) = Some (Z.to_N (reOf cr rm - UK))).
  { unfold placeB. replace ((s1 <=? 2 * LpN (S P)) && (bOf (S P) s1 <=? Z.to_N (KR P - 3 * rm)))%N with true.
    - cbv zeta.
      replace (Z.of_N (Z.to_N (KR P - 3 * rm) - bOf (S P) s1) - lin3d25_window.UoN P - lin3s6_kd.KdC P)%Z
        with (reOf cr rm - UK)%Z.
      + replace (0 <=? reOf cr rm - UK)%Z with true; [reflexivity|]. symmetry. apply Z.leb_le. lia.
      + unfold UK. rewrite Erv. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia.
    - symmetry. apply andb_true_intro. split; apply N.leb_le; [exact Hs1|]. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia. }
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
