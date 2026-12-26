(* lin3xd9_step: e33_run = lin3e33_trunc.e33_trunc with the End24 derivation replaced by a run of the machine. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d25_window lin3e0_fastphi lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e20_asc lin3e20_zone lin3e26_step lin3e26_chk lin3e24_end lin3e32_scal.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e33_trunc.
Unset Lia Cache.
Unset Nia Cache.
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
Notation InvT := (InvT P0 h c c1 kp kc cr).
Local Notation fB_big := (fB_big P0 h c HL cr Hres HP0).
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
  (forall l0 Bs, Arr l0 Bs P s1 n1 (Z.to_N (KR P - 3 * rm)) (den R1 0inf) -[tm]->+ Walk l0 (Bs2 ++ (6 + 3 * s1 + n1)%N :: Bs) a Rr) ->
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
  destruct (fB_big rm Hrm) as [Hf1 Hf2]. fold P in Hf2.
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
  pose proof (HRun lb Ball) as Run3.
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
End Trunc.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e36_deb lin3e36_resK lin3e83_law lin3e35_cst lin3e35_wok lin3e92_crossz lin3e30_gen lin3e35_size lin3e37_lean lin3e92_inv lin3e94_reg lin3e94_trunc lin3e108_end lin3e108_l1 lin3e108_l1s lin3e35_kap lin3e0_fastphi.
From L3 Require lin3e24_law lin3e212_merge.
From L3 Require Import lin3e17_ret lin3m2_ahalf lin3d28_dd lin3e17_val lin3e774_residue lin3e772_index lin3v04_land lin3f01_enter lin3xd9_head lin3xd9_merge.
Local Open Scope Z_scope.
Local Opaque KR.
(* the window of x gives everything about the drop d = UKg P - x at scale q = P-1 *)
Lemma band_drop ka x : (3<=ka)%nat ->
 let P:=PK ka in let q:=(P-1)%nat in let d:=UKg P-x in
 0<=mergeAim ka x -> 2*mergeAim ka x<scale P ->
 RangeZ q (UKg q-d) /\ 7*scale P<=3*d+14 /\ 3*d+14<=8*scale P /\ 0<=UKg q-d.
Proof.
 intros K P q d Pos Low. destruct (scaleP ka K) as (r & R & _ & _ & B). fold P in R.
 assert (Q:q=r) by (unfold q;lia). clearbody q. subst r.
 pose proof (kap_K ka K) as A. fold P in A.
 unfold mergeAim,chargeAt in Pos,Low. fold P in Pos,Low.
 pose proof (AP_UKg q ltac:(lia)) as Aq. pose proof (UKg_gen q ltac:(lia)) as Uq. pose proof (kap_kapG q) as Kq. rewrite Kq in Uq.
 pose proof (kapG_le 3 q) as Kl.
 assert (UP:UKg P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by (rewrite UKg_gen,A by lia;lia).
 pose proof (pow4_L P) as Sp. fold (scale (S P)) in Sp. rewrite scaleS in Sp.
 pose proof (pow4_L q) as Sq. fold (scale (S q)) in Sq. rewrite <-R in Sq.
 assert (Bg:1000*Z.of_nat P<=scale P).
 { pose proof (LpN_lin (q-6)) as L. pose proof (pow4_L (q-6)) as E. fold (scale (S (q-6))) in E.
   rewrite R. replace (S q) with (6+S (q-6))%nat by lia. rewrite scale_add. change (scale 6) with 4096. lia. }
 unfold d. unfold RangeZ,RloN. change (4^Z.of_nat (S q)) with (scale (S q)). rewrite <-R.
 clear Kq A. lia.
Qed.
Section MS.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0v := (P0K ka).
Notation dv := (dK ka).
Notation G0v := (G0K ka).
Notation kcv := (lin3e36_res.kcK ka).
Notation cr := (crK ka).
Notation c1v := (c1Z P0v dv kcv).
Notation kpv := (kpZ P0v kcv).
Notation Pv := (PK ka).
Definition mergedR (t:Z) x w Rr : list run :=
 trailRuns [(Z.to_N t-2)%N;(Z.to_N (mergeStart ka x)-2)%N]
  (sRuns (WOv (2*Pv+2))++(S0,Z.to_N (Z.of_N w-4-mergePaid ka x))::Rr).
Theorem merge_step a m (w:nat) Rr lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  expOK i (S m + 1) -> capK ka <= tokJ ka (i + 2) (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in let x := remT ka (i + 2) (m + 3) in
  valOKh ka (i + 2) (m + 3) ->
  0 <= mergeAim ka x -> 2 * mergeAim ka x < scale Pv ->
  (4100 <= w)%nat -> mergePaid ka x <= Z.of_nat w - 4 ->
  TrL ka a (S m) (6 * LpN Pv)%N [] (trainRuns Pv w Rr) (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists cf', cf -[tm]->+ cf' /\
   TrL ka (a + 2) (m + 1) (L6K ka) [] (mergedR t x (N.of_nat w) Rr) lb cf'.
Proof.
  intros Ha Hm2 Hm1 i He Hcap t x Val Pos Low W Room HI. unfold TrL, TrS, InvS in HI. cbn [runsT runsL] in HI. fold i in HI.
  pose proof (ResOK_K ka nn Hk Hfit 1 a Ha ltac:(lia)) as HRes.
  cbn [chks] in HRes, HI. unfold chk6 in HRes, HI. cbn [resS26] in HI.
  assert (HP0 : (2 <= P0v)%nat) by (pose proof (P0_ge ka Hk); lia).
  assert (HPv : (1 <= Pv)%nat) by (unfold PK; lia).
  assert (He1 : expOK i (m + 1)) by (unfold expOK in *; lia).
  assert (He2 : expOK i (m + 2)) by (unfold expOK in *; lia).
  assert (He3 : expOK (i + 2) (m + 3)) by (unfold expOK in *; lia).
  pose proof (tok_div3 ka Hk (i + 2) (m + 3) ltac:(lia) He3) as D3. fold t x in D3.
  pose proof (KR_UKg Pv HPv) as EKR.
  assert (ERe : reOf cr (remT ka i (m + 2)) = x).
  { rewrite (remT_re ka Hk i (m + 2) ltac:(lia) He2). unfold x. f_equal. lia. }
  set (d := UKg Pv - x).
  assert (Ed3 : 3 * d + 14 = t) by (unfold d; lia).
  destruct (scaleP ka Hk) as (q & Eq & H & H3 & B).
  destruct (band_drop ka x Hk Pos Low) as (HRg & Dlo & Dhi & Hd0).
  replace (Pv - 1)%nat with q in HRg, Hd0 by lia. fold d in HRg, Dlo, Dhi, Hd0.
  pose proof (scale_pos Pv) as Sp0.
  pose proof (remT_resH ka Hk (i + 2) (m + 3) ltac:(lia) Val) as Mod. fold x in Mod.
  assert (HLK : LandP q (Z.to_N (UKg q - d))).
  { replace (UKg q - d) with (x - UKg Pv + UKg q) by (unfold d; ring).
    apply (land_down Pv q (hK ka) (clK ka) x ltac:(lia) (wok_K ka Hk) ltac:(lia) ltac:(lia) Mod).
    replace (x - UKg Pv + UKg q) with (UKg q - d) by (unfold d; ring). exact HRg. }
  (* the state in front of the last gap *)
  pose proof HI as (_ & _ & _ & _ & HT & _ & _).
  pose proof HT as (Hcls & Hrng & Hgeo & _).
  assert (Hm : (1 <= m < length (rzT ka i (S m)))%nat) by (rewrite rzT_len; lia).
  assert (Erm : nth m (rzT ka i (S m)) 0 = remT ka i (m + 2)) by (apply (nth_rzT ka i (S m) m); lia).
  assert (Elast : last (firstn m (rzT ka i (S m))) 0 = remT ka i (m + 1)).
  { rewrite (firstn_rzT ka i (S m) m ltac:(lia)). apply rzT_last. lia. }
  assert (Hcap' : 1021 * vv cr (last (firstn m (rzT ka i (S m))) 0) <= 255 * (AP Pv + 1) + cr).
  { rewrite Elast. apply (cap26_closed ka Hk i (m + 1) ltac:(lia) He1). replace (S (m + 1)) with (m + 2)%nat by lia. exact Hcap. }
  assert (Esk : skipn (S m) (rzT ka i (S m)) = []) by (apply skipn_all2; rewrite rzT_len; lia).
  set (rzp := firstn m (rzT ka i (S m))) in *.
  assert (Hrm : RangeZ Pv (remT ka i (m + 2))).
  { rewrite <- Erm. rewrite Forall_forall in Hrng. apply Hrng. apply nth_In. lia. }
  pose proof (gap_big Pv _ HPv (hl_K ka Hk) Hrm) as Hgb.
  pose proof (re_at cr _ m Hgeo Hm) as Ere. fold rzp in Ere. rewrite Erm in Ere.
  set (re := reOf cr (last rzp 0)) in *.
  assert (Hrm0 : 0 <= remT ka i (m + 2)) by (destruct Hrm as [Hl0 _]; lia).
  assert (HTp : TrG Pv (hK ka) (clK ka) cr rzp) by (apply TrG_firstn; exact HT).
  assert (Hnep : rzp <> []).
  { apply firstn_ne; [lia|]. intro E. rewrite E in Hm. cbn in Hm. lia. }
  destruct (re_class_range Pv (hK ka) (clK ka) cr rzp HPv HTp Hnep (res_K ka Hk) Hcap') as [Hcl Hrg]. fold re in Hcl, Hrg.
  assert (Hre0 : 0 <= re) by (destruct Hrg as [Hl0 _]; lia).
  assert (HLd : LandP Pv (Z.to_N re)).
  { apply (Wok_land Pv (hK ka) (clK ka) (Z.to_N re) (wok_K ka Hk)); rewrite Z2N.id by exact Hre0; assumption. }
  destruct (e9_child Pv HPv (Z.to_N re) HLd) as (Hs1 & _ & _ & HbO & _).
  rewrite Z2N.id in HbO by exact Hre0.
  set (s1 := exS Pv (Z.to_N re)) in *. set (n1 := exN Pv (Z.to_N re)).
  pose proof (hcr0_K ka Hk) as Hcr0.
  assert (Erv : x = 4 * re - 3 * remT ka i (m + 2)) by (rewrite <- ERe, reOf_val, Ere; ring).
  set (G := Z.to_N (KR Pv - 3 * remT ka i (m + 2))) in *.
  assert (Hb : (bOf (S Pv) s1 <= G)%N) by (unfold G; clear - HbO Hgb Hre0 Hrm0 Ere Hcr0; lia).
  assert (Ed : UKg Pv - Z.of_N (G - bOf (S Pv) s1) = d).
  { unfold d, G. rewrite Erv. clear - HbO Hgb Hre0 Hrm0 Ere Hcr0. lia. }
  assert (ExU : UKg Pv - d = x) by (unfold d; ring).
  assert (Mrun : forall l0 Bs,
     5 <= mergeStart ka x /\ Arr l0 Bs Pv s1 n1 G (den (trailRuns [(6 * LpN Pv)%N] (trainRuns Pv w Rr)) 0inf) -[tm]->+
     Walk l0 ([Z.to_N t; (6 * LpN Pv + 2)%N] ++ (6 + 3 * s1 + n1)%N :: Bs) (Z.to_N (mergeStart ka x))
       (sRuns (WOv (2 * Pv + 2)) ++ (S0, Z.to_N (Z.of_N (N.of_nat w) - 4 - mergePaid ka x)) :: Rr)).
  { intros l0 Bs. rewrite trailRuns_den, train_runs. unfold lin3e212_merge.trainS.
    pose proof (merge_run ka d s1 n1 G (N.of_nat w) (den Rr 0inf) Rr l0 Bs Hk) as X. cbv zeta in X. rewrite ExU in X.
    replace (Pv - 1)%nat with q in X by lia.
    specialize (X Mod Pos Low Hs1 Hb Ed HLK Hd0 ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
    rewrite Ed3 in X. replace (q + Pv + 3)%nat with (2 * Pv + 2)%nat in X by lia. exact X. }
  destruct (Mrun 0inf []) as (T5 & _).
  destruct (e33_run P0v (hK ka) (clK ka) c1v kpv kcv (hl_K ka Hk) (wok_K ka Hk) cr (hcr_K ka Hk kcv (debc_K ka Hk)) (res_K ka Hk)
              (hu_K ka Hk) HP0 (debB_K ka Hk) Hcr0
              _ _ _ _ _ _ _ _ lb _ _ _ _ _ cf m [Z.to_N t; (6 * LpN Pv + 2)%N] (Z.to_N (mergeStart ka x))
              (sRuns (WOv (2 * Pv + 2)) ++ (S0, Z.to_N (Z.of_N (N.of_nat w) - 4 - mergePaid ka x)) :: Rr)
              (6 * LpN Pv)%N (mergedR t x (N.of_nat w) Rr) HRes HI Hm Hcap') as (cf' & Run & HI' & _).
  - constructor; [lia|]. constructor; [lia|constructor].
  - lia.
  - intros l0 Bs. change (2 * P0v + 2)%nat with Pv. fold rzp re. fold s1 n1. rewrite Erm. fold G. rewrite Esk.
    exact (proj2 (Mrun l0 Bs)).
  - rewrite gapsR_new. cbn [newGs fst snd app]. unfold mergedR. rewrite trailRuns_den.
    replace (6 * LpN Pv + 2 - 2)%N with (6 * LpN Pv)%N by lia. reflexivity.
  - exists cf'. split; [exact Run|].
    unfold TrL, TrS, InvS. cbn [runsT runsL].
    replace (a + 2 - 4)%nat with (a - 2)%nat by lia. replace (a + 2 - 2)%nat with a by lia.
    replace (i0K ka + a)%nat with (i + 2)%nat by (unfold i; lia).
    fold rzp re in HI'.
    pose proof (nextRs_eq P0v (hK ka) (clK ka) cr (rzT ka i m) true (hl_K ka Hk)) as EN.
    change (2 * P0v + 2)%nat with Pv in EN. 
    assert (HTm : TrG Pv (hK ka) (clK ka) cr (rzT ka i m)) by (rewrite <- (firstn_rzT ka i (S m) m ltac:(lia)); exact HTp).
    specialize (EN HTm). rewrite (nx_grow ka Hk i m ltac:(lia) He1), (rzT_last ka i m ltac:(lia)) in EN.
    unfold re in HI'. rewrite Elast in HI'. unfold rzp in HI'. rewrite (firstn_rzT ka i (S m) m ltac:(lia)) in HI'. rewrite <- EN in HI'.
    assert (E6 : L6K ka = (6 * LpN Pv)%N) by (rewrite <- lin3e0_fastphi.LpF_eq; reflexivity).
    rewrite E6. exact HI'.
Qed.
End MS.
