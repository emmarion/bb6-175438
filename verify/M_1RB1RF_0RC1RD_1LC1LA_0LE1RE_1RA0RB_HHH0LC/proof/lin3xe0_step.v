From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret e103_to_xv8_ftr e17_to_f74_low e19_to_e21_chk e26_to_e485_digits
 e27_to_xv8_fall e33_to_e115_p10 e35_to_e702_cancel e36_to_e78_old e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
From BusyCoq Require BB62 TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap lin3e36_deb.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e36_res lin3e9_unit lin3e9_inv.
Import lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e9_unit lin3e9_inv lin3e83_law lin3e35_cst lin3e35_wok lin3e92_crossz lin3e18_inv
 lin3e20_zone lin3e26_step lin3e26_chk lin3e30_gen.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e94_reg lin3e94_trunc lin3e108_l1s.
Import lin3e11_inv lin3e32_scal lin3e35_size lin3e37_lean lin3e92_inv lin3e33_trunc lin3e94_reg lin3e94_trunc lin3b2_rle lin3e108_end lin3e108_l1
 lin3e108_l1s lin3xd2_trunc.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The late head step on the trail era of lin3e108_l1s (counterpart of lean_step): the contact marker is the last trail
   marker (S m = n), the place at the top depth K = PK-1 fails by df = 4 (t-14)/3 + 12 - Gx, the tape behind Gx starts with a
   marker of gap Hw.  Result: the trail with no stored object (objs = []) and the right side lateRuns K 0 t e g R2. *)
Section Late.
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
Definition lateObj (t : Z) (Gx Hw : N) (R2 : list run) : list run :=
  let df := 4 * ((t - 14) / 3) + 12 - Z.of_N Gx in
  lateRuns (Pv - 1) 0 (Z.to_N t) (N.of_nat (3 + Z.to_nat (3 * df - 13))) (Z.to_N (Z.of_N Hw - 4 * df + 12)) R2.
Theorem late_step a n m Gx R R2 Hw lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m)%nat -> S m = n ->
  let i := (i0K ka + (a - 2))%nat in let K := (Pv - 1)%nat in
  expOK i (n + 1) -> (hK ka <= K)%nat ->
  capK ka <= tokJ ka (i + 2) (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in
  2 * 4 ^ Z.of_nat (S K) + 27 <= t -> t <= 3 * (UKg K - Z.of_N (RloN K)) + 14 -> (4096 <= Gx)%N ->
  let df := 4 * ((t - 14) / 3) + 12 - Z.of_N Gx in
  lin3d27_death.Kd (K - 1) + lin3d16_comp.Tthr (K - 1) <= df -> df <= UKg (K - 1) -> Z.even (lin3d27_death.Kd (K - 1) - df) = true ->
  0 <= Z.of_N Hw - 4 * df + 12 ->
  den R 0inf = trailR [Hw] (den R2 0inf) ->
  TrL ka a n Gx [] R (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrL ka (a + 2) (m + 1) (L6K ka) [] (lateObj t Gx Hw R2) lb cf'.
Proof.
  intros Ha Hm2 Hm1 Hmn i K He HhK Hcap t Ht1 Ht2 HGx df W1 W2 W3 W4 ER HI. unfold TrL, TrS, InvS in HI. cbn [runsT runsL] in HI. fold i in HI.
  pose proof (ResOK_K ka nn Hk Hfit 1 a Ha ltac:(lia)) as HRes.
  cbn [chks] in HRes, HI. unfold chk6 in HRes, HI. cbn [resS26] in HI.
  assert (HP0 : (2 <= P0v)%nat) by (pose proof (P0_ge ka Hk); lia).
  assert (HK7 : (7 <= K)%nat) by (unfold hK in HhK; destruct (Nat.odd ka); lia).
  assert (HK1 : (1 <= K)%nat) by lia.
  assert (HPv : (1 <= Pv)%nat) by lia.
  assert (EK : Pv = (K + 1)%nat) by (unfold K; lia).
  assert (He1 : expOK i (m + 1)) by (unfold expOK in *; lia).
  assert (He2 : expOK i (m + 2)) by (unfold expOK in *; (clear - HK1 HK7 Ha He Hm1 Hmn K i;lia)).
  assert (He3 : expOK (i + 2) (m + 3)) by (unfold expOK in *; lia).
  pose proof (tok_div3 ka Hk (i + 2) (m + 3) ltac:(clear - Hm1;lia) He3) as D3. fold t in D3.
  pose proof (KR_UKg Pv HPv) as EKR.
  assert (ERe : reOf cr (remT ka i (m + 2)) = remT ka (i + 2) (m + 3)).
  { rewrite (remT_re ka Hk i (m + 2) ltac:(lia) He2). f_equal. lia. }
  set (d := UKg Pv - remT ka (i + 2) (m + 3)).
  assert (Ed3 : 3 * d + 14 = t) by (unfold d; lia).
  assert (Edd : (t - 14) / 3 = d).
  { rewrite <- Ed3. replace (3 * d + 14 - 14) with (d * 3) by ring. apply Z.div_mul. lia. }
  unfold lateObj. fold K. unfold df in *. clear df. rewrite Edd in *.
  pose proof (AP_UKg K HK1) as EAK.
  pose proof (pow4_Lp K) as E4. apply (f_equal Z.of_N) in E4. rewrite N2Z.inj_pow, nat_N_Z in E4. change (Z.of_N 4) with 4 in E4.
  assert (H48 : 4 ^ 8 <= 4 ^ Z.of_nat (S K)) by (apply Z.pow_le_mono_r; (clear - HK7 K;lia)).
  change (4 ^ 8) with 65536 in H48.
  assert (HRg : RangeZ K (UKg K - d)).
  { pose proof (UKg_gen K HK1) as EUg. unfold RangeZ. unfold RloN in *. split; [lia|]. split; (clear - E4 EAK EUg Ed3 HK1 HK7 Ha Ht1 Ht2 K d t;lia). }
  destruct (e33_late P0v (hK ka) (clK ka) c1v kpv kcv (hl_K ka Hk) (wok_K ka Hk) cr (hcr_K ka Hk kcv (debc_K ka Hk)) (res_K ka Hk)
              (hu_K ka Hk) HP0 (debB_K ka Hk) (hcr0_K ka Hk)
              _ _ _ _ _ _ _ _ lb _ _ _ _ R R2 Hw cf m K 0%nat HRes HI Hm1 ltac:(rewrite rzT_len; exact Hmn) ltac:(clear - HK7 K;lia) HhK
              ltac:(unfold PK in *; (clear - EK HK1 HK7 Ha K;lia)) ER) as (cf' & Run & HI').
  - rewrite (firstn_rzT ka i n m ltac:(clear - Hmn;lia)), (rzT_last ka i m ltac:(clear - Hm1;lia)).
    apply (cap26_closed ka Hk i (m + 1) ltac:(lia) He1). replace (S (m + 1)) with (m + 2)%nat by (clear;lia). exact Hcap.
  - rewrite (nth_rzT ka i n m ltac:(clear - Hmn;lia)), ERe. change (2 * P0v + 2)%nat with Pv. exact HRg.
  - exact HGx.
  - rewrite (nth_rzT ka i n m ltac:(clear - Hmn;lia)), ERe. change (2 * P0v + 2)%nat with Pv. fold d. exact W1.
  - rewrite (nth_rzT ka i n m ltac:(lia)), ERe. change (2 * P0v + 2)%nat with Pv. fold d. exact W2.
  - rewrite (nth_rzT ka i n m ltac:(lia)), ERe. change (2 * P0v + 2)%nat with Pv. fold d. exact W3.
  - rewrite (nth_rzT ka i n m ltac:(lia)), ERe. change (2 * P0v + 2)%nat with Pv. fold d. exact W4.
  - exists cf'. split; [exact Run|].
    unfold TrL, TrS, InvS. cbn [runsT runsL].
    replace (a + 2 - 4)%nat with (a - 2)%nat by lia. replace (a + 2 - 2)%nat with a by lia.
    replace (i0K ka + a)%nat with (i + 2)%nat by (unfold i; lia).
    rewrite (firstn_rzT ka i n m ltac:(clear - Hmn;lia)), (rzT_last ka i m ltac:(clear - Hm1;lia)) in HI'.
    rewrite (nth_rzT ka i n m ltac:(lia)), ERe in HI'.
    change (2 * P0v + 2)%nat with Pv in HI'. fold d in HI'. rewrite Ed3 in HI'.
    assert (HTp : TrG Pv (hK ka) (clK ka) cr (rzT ka i m)).
    { pose proof HI as (_ & _ & _ & _ & HT & _ & _). rewrite <- (firstn_rzT ka i n m ltac:(lia)). apply TrG_firstn. exact HT. }
    pose proof (nextRs_eq P0v (hK ka) (clK ka) cr (rzT ka i m) true (hl_K ka Hk) HTp) as EN.
    change (2 * P0v + 2)%nat with Pv in EN. rewrite (nx_grow ka Hk i m ltac:(clear - Hm1;lia) He1), (rzT_last ka i m ltac:(clear - Hm1;lia)) in EN. rewrite <- EN in HI'.
    replace (N.of_nat (6 * Lp Pv)) with (L6K ka) in HI'.
    2:{ rewrite lin3e0_fastphi.LpF_eq, LpN_eq. unfold PK. lia. }
    exact HI'.
Qed.
End Late.
