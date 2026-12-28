From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d25_to_e24_law_p1 e0_to_e0_fastphi e108_to_xv8_fall e12_to_e12_place
 e21_to_e196_balance e26_to_e34_link e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e83_to_e105_model e89_to_e493_accept e89_to_e701_range
 e9_to_e16_pi.
From BusyCoq Require BB62 TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e36_deb.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e9_inv.
Import lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e9_unit lin3e9_inv lin3e83_law lin3e35_cst lin3e35_wok lin3e92_crossz lin3e18_inv
 lin3e20_zone lin3e26_step lin3e26_chk lin3e30_gen.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e24_end lin3e94_reg lin3e94_trunc.
Import lin3e12_place lin3e12_ret lin3e24_end lin3e11_inv lin3e32_scal lin3e35_size lin3e37_lean lin3e92_inv lin3e33_trunc lin3e94_reg lin3e94_trunc lin3b2_rle
 lin3e108_end lin3e108_l1.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section LS.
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
Inductive obL : Type :=
| OFull (o : obj)
| OLean (K jj : nat) (t g : N) (Gs : list N).
Fixpoint runsL (objs : list obL) (R : list run) : list run :=
  match objs with
  | [] => R
  | OFull o :: tl => runsA Pv (Some (fst o)) (trailRuns (snd o) (runsL tl R))
  | OLean K jj t g Gs :: tl => leanRuns K jj t g (trailRuns Gs (runsL tl R))
  end.
Definition TrL (a n : nat) (Gx : N) (objs : list obL) (R : list run) (l : side) (cf : Q * tape) : Prop :=
  TrS ka a n Gx [] (runsL objs R) l cf.
Definition GsT (i n : nat) (Gx : N) : list N := map (fun j => Z.to_N (tokJ ka i j - 2)) (seq 2 n) ++ [Gx].
Definition leanT (i n m K : nat) (Gx : N) : obL :=
  let t := tokJ ka (i + 2) (m + 3) in
  let H := nth (S m) (GsT i n Gx) 0%N in
  OLean K (Pv - K - 1) (Z.to_N t) (Z.to_N (Z.of_N H - 4 * ((t - 14) / 3) - 12)) (skipn (S (S m)) (GsT i n Gx)).
Lemma gaps_rzT i n : expOK i (n + 1) ->
  lin3e11_inv.gapsOf Pv (rzT ka i n) = map (fun j => Z.to_N (tokJ ka i j - 2)) (seq 2 n).
Proof.
  intro He. pose proof (skipn_rzT ka i n 0) as E. cbn [skipn] in E. rewrite Nat.sub_0_r in E. rewrite E.
  unfold lin3e11_inv.gapsOf. rewrite map_map. apply map_ext_in. intros j Hj. apply in_seq in Hj. cbv beta. f_equal.
  pose proof (tok_div3 ka Hk i j ltac:(lia) ltac:(unfold expOK in *; lia)). lia.
Qed.
Theorem full_step a n m Gx objs R lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m < n)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  expOK i (n + 1) -> capK ka <= tokJ ka (i + 2) (m + 2) -> tokJ ka (i + 2) (m + 3) <= 14 ->
  TrL a n Gx objs R (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrL (a + 2) (m + 1) (L6K ka) (OFull (objT ka i n m Gx) :: objs) R lb cf'.
Proof.
  intros Ha Hm2 Hm i He Hcap Hpl HI.
  exact (trunc_step ka nn Hk Hfit a n m Gx [] (runsL objs R) lb cf Ha Hm2 Hm He Hcap Hpl HI).
Qed.
(* One step of a trail whose head dies at the marker K < P with the deficit (t - 14) / 3: down to K, across the next gap H, then what HE says. In front of
   the new trail stand the blocks bs and the dead train of Lf markers. lean_step stops at once, lin3xv8_fstep.fall_stepE falls on. *)
Theorem climb_step a n m K Gx objs R H X bs Lf Rr lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m)%nat -> (S m <= n)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  expOK i (n + 1) -> (hK ka <= K)%nat -> (K < Pv)%nat ->
  capK ka <= tokJ ka (i + 2) (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in
  2 * 4 ^ Z.of_nat (S K) + 27 <= t -> t <= 3 * (UKg K - Z.of_N (RloN K)) + 14 ->
  den (trailRuns (lin3e11_inv.gapsOf Pv (skipn (S m) (rzT ka i n)) ++ [Gx]) (runsL objs R)) 0inf = trailR [H] X ->
  (1024 <= (t - 14) / 3 -> (4096 <= H)%N) ->
  (forall s' n' Bs, (s' <= 2 * LpN (S K))%N -> 0 <= (t - 14) / 3 <= UKg K -> Z.of_N (bOf (S K) s') = 8 + 4 * ((t - 14) / 3) - UKg K ->
    End24 Bs K s' n' (H - 4) X (bs ++ (6 + 3 * s' + n')%N :: Bs) (N.of_nat (6 * Lp Lf + 2)) Rr) ->
  TrL a n Gx objs R (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrL (a + 2) (m + 1) (L6K ka) [] (trailRuns (fallGs K (Pv - K - 1) (Z.to_N t) bs Lf) Rr) lb cf'.
Proof.
  intros Ha Hm2 Hm1 Hmn i He HhK HKP Hcap t Ht1 Ht2 ER1 HH HE HI. unfold TrL, TrS, InvS in HI. cbn [runsT] in HI. fold i in HI.
  pose proof (ResOK_K ka nn Hk Hfit 1 a Ha ltac:(lia)) as HRes.
  cbn [chks] in HRes, HI. unfold chk6 in HRes, HI. cbn [resS26] in HI.
  assert (HP0 : (2 <= P0v)%nat) by (pose proof (P0_ge ka Hk); lia).
  assert (HK7 : (7 <= K)%nat) by (unfold hK in HhK; destruct (Nat.odd ka); lia).
  assert (HK1 : (1 <= K)%nat) by lia.
  assert (HPv : (1 <= Pv)%nat) by lia.
  assert (He1 : expOK i (m + 1)) by (unfold expOK in *; lia).
  assert (He2 : expOK i (m + 2)) by (unfold expOK in *; lia).
  assert (He3 : expOK (i + 2) (m + 3)) by (unfold expOK in *; lia).
  pose proof (tok_div3 ka Hk (i + 2) (m + 3) ltac:(clear - Hm1;lia) He3) as D3. fold t in D3.
  pose proof (KR_UKg Pv HPv) as EKR.
  assert (ERe : reOf cr (remT ka i (m + 2)) = remT ka (i + 2) (m + 3)).
  { rewrite (remT_re ka Hk i (m + 2) ltac:(lia) He2). f_equal. clear;lia. }
  set (d := UKg Pv - remT ka (i + 2) (m + 3)).
  assert (Ed3 : 3 * d + 14 = t) by (unfold d; lia).
  assert (Edd : (t - 14) / 3 = d).
  { rewrite <- Ed3. replace (3 * d + 14 - 14) with (d * 3) by ring. apply Z.div_mul. clear;lia. }
  rewrite Edd in HH, HE.
  pose proof (AP_UKg K HK1) as EAK.
  pose proof (pow4_Lp K) as E4. apply (f_equal Z.of_N) in E4. rewrite N2Z.inj_pow, nat_N_Z in E4. change (Z.of_N 4) with 4 in E4.
  assert (H48 : 4 ^ 8 <= 4 ^ Z.of_nat (S K)) by (apply Z.pow_le_mono_r; lia).
  change (4 ^ 8) with 65536 in H48.
  assert (HRg : RangeZ K (UKg K - d)).
  { pose proof (UKg_gen K HK1) as EUg. unfold RangeZ. unfold RloN in *. split; [(clear - Ed3 HK1 Ha Ht2 d t;lia)|]. split; (clear - E4 EAK EUg Ed3 HK1 HK7 Ha Ht1 Ht2 d t;lia). }
  destruct (e33_climb P0v (hK ka) (clK ka) c1v kpv kcv (hl_K ka Hk) (wok_K ka Hk) cr (hcr_K ka Hk kcv (debc_K ka Hk)) (res_K ka Hk)
              (hu_K ka Hk) HP0 (debB_K ka Hk) (hcr0_K ka Hk)
              _ _ _ _ _ _ _ _ lb _ _ _ _ _ cf m K (Pv - K - 1)%nat H X bs Lf Rr HRes HI Hm1 ltac:(rewrite rzT_len; exact Hmn) HK1 HhK
              ltac:(unfold PK in *; lia) ER1) as (cf' & Run & HI').
  - rewrite (firstn_rzT ka i n m ltac:(clear - Hmn;lia)), (rzT_last ka i m ltac:(clear - Hm1;lia)).
    apply (cap26_closed ka Hk i (m + 1) ltac:(lia) He1). replace (S (m + 1)) with (m + 2)%nat by lia. exact Hcap.
  - rewrite (nth_rzT ka i n m ltac:(lia)), ERe. change (2 * P0v + 2)%nat with Pv. exact HRg.
  - apply HH. clear - H48 Ht1 Ed3. lia.
  - rewrite (nth_rzT ka i n m ltac:(clear - Hmn;lia)), ERe. change (2 * P0v + 2)%nat with Pv. fold d. exact HE.
  - exists cf'. split; [exact Run|].
    unfold TrL, TrS, InvS. cbn [runsT runsL].
    replace (a + 2 - 4)%nat with (a - 2)%nat by (clear - HK1 Ha;lia). replace (a + 2 - 2)%nat with a by lia.
    replace (i0K ka + a)%nat with (i + 2)%nat by (unfold i; lia).
    rewrite (firstn_rzT ka i n m ltac:(clear - Hmn;lia)), (rzT_last ka i m ltac:(clear - Hm1;lia)) in HI'.
    rewrite (nth_rzT ka i n m ltac:(lia)), ERe in HI'.
    change (2 * P0v + 2)%nat with Pv in HI'. fold d in HI'. rewrite Ed3 in HI'.
    assert (HTp : TrG Pv (hK ka) (clK ka) cr (rzT ka i m)).
    { pose proof HI as (_ & _ & _ & _ & HT & _ & _). rewrite <- (firstn_rzT ka i n m ltac:(clear - Hmn;lia)). apply TrG_firstn. exact HT. }
    pose proof (nextRs_eq P0v (hK ka) (clK ka) cr (rzT ka i m) true (hl_K ka Hk) HTp) as EN.
    change (2 * P0v + 2)%nat with Pv in EN. rewrite (nx_grow ka Hk i m ltac:(clear - Hm1;lia) He1), (rzT_last ka i m ltac:(clear - Hm1;lia)) in EN. rewrite <- EN in HI'.
    replace (N.of_nat (6 * Lp Pv)) with (L6K ka) in HI'.
    2:{ rewrite lin3e0_fastphi.LpF_eq, LpN_eq. unfold PK. lia. }
    exact HI'.
Qed.
Theorem lean_step a n m K Gx objs R lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m)%nat -> (S m <= n)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  expOK i (n + 1) -> (hK ka <= K)%nat -> (K < Pv)%nat ->
  capK ka <= tokJ ka (i + 2) (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in
  2 * 4 ^ Z.of_nat (S K) + 27 <= t -> t <= 3 * (UKg K - Z.of_N (RloN K)) + 14 ->
  4 * ((t - 14) / 3) + 12 <= Z.of_N (nth (S m) (GsT i n Gx) 0%N) ->
  TrL a n Gx objs R (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrL (a + 2) (m + 1) (L6K ka) (leanT i n m K Gx :: objs) R lb cf'.
Proof.
  intros Ha Hm2 Hm1 Hmn i He HhK HKP Hcap t Ht1 Ht2 Hpl HI.
  set (Gs := GsT i n Gx) in *. set (H := nth (S m) Gs 0%N) in *. set (Rt := trailRuns (skipn (S (S m)) Gs) (runsL objs R)).
  assert (ER1 : den (trailRuns (lin3e11_inv.gapsOf Pv (skipn (S m) (rzT ka i n)) ++ [Gx]) (runsL objs R)) 0inf = trailR [H] (den Rt 0inf)).
  { rewrite (gaps_skip108 Pv (rzT ka i n) Gx (S m) ltac:(rewrite rzT_len; exact Hmn)), (gaps_rzT i n He). fold (GsT i n Gx). fold Gs.
    rewrite (skipn_nth108 Gs 0%N (S m)) by (unfold Gs, GsT; rewrite length_app, length_map, length_seq; cbn [length]; lia). exact (trailRuns_den [H] Rt). }
  refine (climb_step a n m K Gx objs R H _ [] K (trRuns (dtr K) (endRuns (Z.to_N (Z.of_N H - 4 * ((t - 14) / 3) - 12)) Rt)) lb cf
    Ha Hm2 Hm1 Hmn He HhK HKP Hcap Ht1 Ht2 ER1 _ _ HI); fold i t; [intro D; clear - D Hpl; lia|].
  intros s' n' Bs Hs' Hd Eb. assert (HK1 : (1 <= K)%nat) by (unfold hK in HhK; destruct (Nat.odd ka); lia).
  apply (E_place Bs K s' n' (H - 4)%N _ Rt HK1). apply (place_at K s' _ _ Hs'); clear - Hd Eb Hpl; lia.
Qed.
Lemma lean_last i n Gx : nth n (GsT i n Gx) 0%N = Gx.
Proof. unfold GsT. rewrite app_nth2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq, Nat.sub_diag. reflexivity. Qed.
Theorem lean_tok i n m Gx : (1 <= m)%nat -> (S m < n)%nat -> expOK i (n + 1) ->
  let t := tokJ ka (i + 2) (m + 3) in
  nth (S m) (GsT i n Gx) 0%N = Z.to_N (tokJ ka i (m + 3) - 2) /\
  tokJ ka i (m + 3) - 2 - 4 * ((t - 14) / 3) - 12 = (14 - tokJ ka (i + 2) (m + 4)) / 3.
Proof.
  intros Hm1 Hmn He t.
  assert (HPv : (1 <= Pv)%nat) by (unfold PK; lia).
  assert (He2' : expOK i (m + 3)) by (unfold expOK in *; lia).
  assert (He3 : expOK (i + 2) (m + 3)) by (unfold expOK in *; lia).
  assert (He4 : expOK (i + 2) (m + 4)) by (unfold expOK in *; lia).
  pose proof (tok_div3 ka Hk (i + 2) (m + 3) ltac:(lia) He3) as D3. fold t in D3.
  pose proof (tok_div3 ka Hk (i + 2) (m + 4) ltac:(lia) He4) as D4.
  pose proof (tok_div3 ka Hk i (m + 3) ltac:(lia) He2') as D5.
  pose proof (KR_UKg Pv HPv) as EKR.
  pose proof (remT_f ka Hk i (m + 3) ltac:(lia) He2') as EF.
  pose proof (remT_re ka Hk i (m + 3) ltac:(lia) He2') as ERe'. replace (S (m + 3)) with (m + 4)%nat in ERe' by lia.
  rewrite reOf_val in ERe'.
  split.
  - unfold GsT. rewrite app_nth1 by (rewrite length_map, length_seq; lia).
    rewrite (nth_indep _ 0%N (Z.to_N (tokJ ka i 0 - 2))) by (rewrite length_map, length_seq; lia).
    rewrite (map_nth (fun j => Z.to_N (tokJ ka i j - 2))), seq_nth by lia. f_equal. f_equal. f_equal. lia.
  - set (d := UKg Pv - remT ka (i + 2) (m + 3)).
    assert (Ed3 : 3 * d + 14 = t) by (unfold d; lia).
    replace ((t - 14) / 3) with d.
    2:{ rewrite <- Ed3. replace (3 * d + 14 - 14) with (d * 3) by ring. symmetry. apply Z.div_mul. lia. }
    replace (14 - tokJ ka (i + 2) (m + 4)) with ((remT ka (i + 2) (m + 4) - UKg Pv) * 3) by lia. rewrite Z.div_mul by lia. unfold d. lia.
Qed.
Fixpoint trlOK (i n : nat) (Gx : N) (ms : list (nat * option nat)) : Prop :=
  match ms with
  | [] => True
  | (m, None) :: tl => (1 <= m < n)%nat /\ capK ka <= tokJ ka (i + 2) (m + 2) /\ tokJ ka (i + 2) (m + 3) <= 14 /\ trlOK (i + 2) (m + 1) (L6K ka) tl
  | (m, Some K) :: tl => (1 <= m)%nat /\ (S m <= n)%nat /\ (hK ka <= K)%nat /\ (K < Pv)%nat /\ capK ka <= tokJ ka (i + 2) (m + 2) /\
       2 * 4 ^ Z.of_nat (S K) + 27 <= tokJ ka (i + 2) (m + 3) /\ tokJ ka (i + 2) (m + 3) <= 3 * (UKg K - Z.of_N (RloN K)) + 14 /\
       4 * ((tokJ ka (i + 2) (m + 3) - 14) / 3) + 12 <= Z.of_N (nth (S m) (GsT i n Gx) 0%N) /\ trlOK (i + 2) (m + 1) (L6K ka) tl
  end.
Fixpoint trlN (n : nat) (ms : list (nat * option nat)) : nat := match ms with [] => n | (m, _) :: tl => trlN (m + 1) tl end.
Fixpoint trlG (Gx : N) (ms : list (nat * option nat)) : N := match ms with [] => Gx | _ :: tl => trlG (L6K ka) tl end.
Fixpoint trlO (i n : nat) (Gx : N) (objs : list obL) (ms : list (nat * option nat)) : list obL :=
  match ms with
  | [] => objs
  | (m, None) :: tl => trlO (i + 2) (m + 1) (L6K ka) (OFull (objT ka i n m Gx) :: objs) tl
  | (m, Some K) :: tl => trlO (i + 2) (m + 1) (L6K ka) (leanT i n m K Gx :: objs) tl
  end.
Theorem trl_era : forall ms a n Gx objs R lb cf, (4 <= a)%nat -> (a + 2 * length ms <= nn + 1)%nat ->
  let i := (i0K ka + (a - 2))%nat in
  expOK i (n + 1) -> trlOK i n Gx ms ->
  TrL a n Gx objs R (resS26 lb (chks P0v dv G0v a (length ms))) cf ->
  exists cf', cf -[tm]->* cf' /\ TrL (a + 2 * length ms) (trlN n ms) (trlG Gx ms) (trlO i n Gx objs ms) R lb cf'.
Proof.
  induction ms as [|[m o] ms IH]; intros a n Gx objs R lb cf Ha Hl i He HO HI.
  - cbn [length trlN trlG trlO] in *. exists cf. split; [apply evstep_refl|]. replace (a + 2 * 0)%nat with a by lia. exact HI.
  - cbn [length] in *.
    change (chks P0v dv G0v a (S (length ms))) with (chk6 P0v dv G0v a :: chks P0v dv G0v (S (S a)) (length ms)) in HI.
    assert (HI1 : TrL a n Gx objs R (resS26 (resS26 lb (chks P0v dv G0v (S (S a)) (length ms))) (chks P0v dv G0v a 1)) cf) by exact HI.
    assert (Ei : (i0K ka + (a + 2 - 2))%nat = (i + 2)%nat) by (unfold i; lia).
    assert (X : exists ob cf1, cf -[tm]->+ cf1 /\ (m <= n)%nat /\ trlOK (i + 2) (m + 1) (L6K ka) ms /\
                  trlO i n Gx objs ((m, o) :: ms) = trlO (i + 2) (m + 1) (L6K ka) (ob :: objs) ms /\
                  TrL (a + 2) (m + 1) (L6K ka) (ob :: objs) R (resS26 lb (chks P0v dv G0v (S (S a)) (length ms))) cf1).
    { destruct o as [K|]; cbn [trlOK] in HO.
      - destruct HO as (Hm1 & Hmn & HhK & HKP & Hc & Ht1 & Ht2 & Hp & HO').
        destruct (lean_step a n m K Gx objs R _ cf Ha ltac:(lia) Hm1 Hmn He HhK HKP Hc Ht1 Ht2 Hp HI1) as (cf1 & Run1 & I1).
        exists (leanT i n m K Gx), cf1. split; [exact Run1|]. split; [lia|]. split; [exact HO'|]. split; [reflexivity|exact I1].
      - destruct HO as (Hm & Hc & Hp & HO').
        destruct (full_step a n m Gx objs R _ cf Ha ltac:(lia) Hm He Hc Hp HI1) as (cf1 & Run1 & I1).
        exists (OFull (objT ka i n m Gx)), cf1. split; [exact Run1|]. split; [lia|]. split; [exact HO'|]. split; [reflexivity|exact I1]. }
    destruct X as (ob & cf1 & Run1 & Hmn & HO' & EO & I1).
    replace (S (S a)) with (a + 2)%nat in I1 by lia.
    destruct (IH (a + 2)%nat (m + 1)%nat (L6K ka) (ob :: objs) R lb cf1 ltac:(lia) ltac:(lia)
                ltac:(rewrite Ei; unfold expOK in *; lia) ltac:(rewrite Ei; exact HO') I1) as (cf2 & Run2 & I2).
    exists cf2. split; [eapply evstep_trans; [apply progress_evstep; exact Run1|exact Run2]|].
    cbn [trlN trlG]. rewrite EO. rewrite Ei in I2. replace (a + 2 * S (length ms))%nat with (a + 2 + 2 * length ms)%nat by lia. exact I2.
Qed.
End LS.
