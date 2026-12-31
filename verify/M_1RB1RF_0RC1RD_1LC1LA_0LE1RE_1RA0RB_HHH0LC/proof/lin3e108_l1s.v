From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_e24_law_p1 e0_to_e0_fastphi landing e108_to_xv8_fall e21_to_e196_balance e33_to_e108_tow
 e35_to_e702_origin e37_to_e127_toti e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e9_inv lin3e94_reg.
Import lin3e9_unit lin3e9_inv lin3e83_law lin3e35_wok lin3e92_crossz lin3e20_zone.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e94_trunc.
Import lin3e24_law lin3e37_lean lin3e92_inv lin3e94_trunc lin3b2_rle lin3e108_end lin3e108_l1 lin3e451_pairs.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section LS.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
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
  TrS ka a n Gx (runsL objs R) l cf.
Definition GsT (i n : nat) (Gx : N) : list N := map (fun j => Z.to_N (tokJ ka i j - 2)) (seq 2 n) ++ [Gx].
Definition leanT (i n m K : nat) (Gx : N) : obL :=
  let t := tokJ ka (i + 2) (m + 3) in
  let H := nth (S m) (GsT i n Gx) 0%N in
  OLean K (Pv - K - 1) (Z.to_N t) (Z.to_N (Z.of_N H - 4 * ((t - 14) / 3) - 12)) (skipn (S (S m)) (GsT i n Gx)).
Theorem full_step a n m Gx objs R lb cf : lin3e78_old.fits ka (S a) -> (1 <= m < n)%nat ->
  let i := (a - 2)%nat in
  capK ka <= tokJ ka (i + 2) (m + 2) -> tokJ ka (i + 2) (m + 3) <= 14 ->
  TrL a n Gx objs R (residual ka a 2 lb) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrL (a + 2) (m + 1) (L6K ka) (OFull (objT ka i n m Gx) :: objs) R lb cf'.
Proof. exact (trunc_step ka Hk a n m Gx (runsL objs R) lb cf). Qed.
(* One step of a trail whose head dies at the marker K < P with the deficit (t - 14) / 3. It lands there as the lean visit of a row does
   (lin3e108_tow.lean_endG), and the next gap H pays. *)
Theorem lean_step a n m K Gx objs R lb cf : lin3e78_old.fits ka (S a) -> (S m <= n)%nat ->
  let i := (a - 2)%nat in
  (hK ka <= K)%nat -> (K < Pv)%nat ->
  capK ka <= tokJ ka (i + 2) (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in
  2 * 4 ^ Z.of_nat (S K) + 27 <= t -> t <= 3 * (UKg K - Z.of_N (RloN K)) + 14 ->
  4 * ((t - 14) / 3) + 12 <= Z.of_N (nth (S m) (GsT i n Gx) 0%N) ->
  TrL a n Gx objs R (residual ka a 2 lb) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrL (a + 2) (m + 1) (L6K ka) (leanT i n m K Gx :: objs) R lb cf'.
Proof.
  intros Hfit Hmn i HhK HKP Hcap t Ht1 Ht2 Hpl HI.
  set (Gs := GsT i n Gx) in *. set (H := nth (S m) Gs 0%N) in *. set (Rt := trailRuns (skipn (S (S m)) Gs) (runsL objs R)).
  assert (ER1 : den (trailRuns (map (fun j => Z.to_N (tokJ ka i j - 2)) (seq (m + 3) (n - S m)) ++ [Gx]) (runsL objs R)) 0inf = trailR [H] (den Rt 0inf)).
  { assert (E : skipn (S m) Gs = map (fun j => Z.to_N (tokJ ka i j - 2)) (seq (m + 3) (n - S m)) ++ [Gx]).
    { unfold Gs, GsT. rewrite skipn_app, length_map, length_seq, skipn_map, skipn_seq94.
      replace (S m - n)%nat with 0%nat by lia. replace (2 + S m)%nat with (m + 3)%nat by lia. reflexivity. }
    rewrite <- E, (skipn_nth108 Gs 0%N (S m)) by (unfold Gs, GsT; rewrite length_app, length_map, length_seq; cbn [length]; lia).
    exact (trailRuns_den [H] Rt). }
  pose proof (proj1 (proj2 HI)) as V. fold i in V.
  assert (HK7 : (7 <= K)%nat) by (unfold hK in HhK; destruct (Nat.odd ka); lia).
  assert (HK1 : (1 <= K)%nat) by lia.
  assert (V3 : valOK ka (i + 2) (m + 3)) by (unfold valOK in *; lia).
  destruct (trail_turn ka Hk a n m Gx (runsL objs R) lb cf Hfit ltac:(lia) Hcap HI)
    as (s & k & G & Hs & Hb & EG & Next). fold i in Hb, EG, Next. rewrite ER1 in Next.
  pose proof (tok_div3 ka Hk (i + 2) (m + 3) (valOKh_exp ka Hk _ _ V3)) as D3. fold t in D3.
  pose proof (KR_UKg Pv ltac:(lia)) as EKR.
  set (d := UKg Pv - remT ka (i + 2) (m + 3)).
  assert (Ed3 : 3 * d + 14 = t) by (unfold d; lia).
  assert (Edd : (t - 14) / 3 = d).
  { rewrite <- Ed3. replace (3 * d + 14 - 14) with (d * 3) by ring. apply Z.div_mul. clear;lia. }
  pose proof (lin3z04_blk.pow_L K) as E4. apply (f_equal Z.of_N) in E4. rewrite N2Z.inj_pow, nat_N_Z in E4. change (Z.of_N 4) with 4 in E4.
  assert (H48 : 4 ^ 8 <= 4 ^ Z.of_nat (S K)) by (apply Z.pow_le_mono_r; lia).
  assert (HLK : Lands K (UKg K - d)).
  { pose proof (AP_UKg K HK1) as EAK. pose proof (UKg_gen K HK1) as EUg. replace (UKg K - d) with (remT ka (i + 2) (m + 3) - UKg Pv + UKg K) by (unfold d; ring).
    apply (root_lands ka K); [exact Hk|clear - HhK HKP; lia|apply (remT_resH ka Hk); exact V3|].
    unfold RloN in Ht2. clear - E4 EAK EUg Ed3 HK7 Ht1 Ht2 d. unfold d in *. lia. }
  assert (HH : (32 * N.of_nat K + 30 <= H)%N).
  { pose proof (LpN_lin K) as L. clear - L E4 Hpl Ht1. subst t. lia. }
  assert (EP : Pv = (K + S (Pv - K - 1))%nat) by (clear - HKP; lia).
  unfold leanT. fold i t Gs H. cbv zeta. rewrite Edd in Hpl |- *. set (jj := (Pv - K - 1)%nat) in *. set (g := Z.to_N (Z.of_N H - 4 * d - 12)).
  assert (Ed : UKg (K + S jj) - Z.of_N (G - bOf (S (K + S jj)) s) = d) by (rewrite <- EP, EG; unfold d; ring).
  pose proof (lin3e108_tow.lean_endG K jj [] s k G H g (Z.to_N t) Rt ltac:(lia) ltac:(rewrite <- EP; exact Hs) ltac:(rewrite <- EP; exact Hb)) as C.
  cbv zeta in C. rewrite Ed in C. specialize (C HLK HH ltac:(unfold g; clear - Hpl; lia) ltac:(clear - Ed3 Ht1 H48; lia)).
  pose proof (end24_walk (K + S jj) s k G _ (Z.to_N t :: frB K (S jj)) _ _ _ C) as Run.
  rewrite gapsR_new, newGs_lean in Run. cbn [fst snd] in Run. rewrite <- EP in Run.
  replace (N.to_nat (N.of_nat (6 * Lp Pv + 2) - 2)) with (N.to_nat (L6K ka)) in Run by (rewrite LpN_eq; unfold PK; clear; lia).
  rewrite <- (trailRuns_den (leanGs K jj (Z.to_N t))) in Run. exact (Next _ _ Run).
Qed.
End LS.
