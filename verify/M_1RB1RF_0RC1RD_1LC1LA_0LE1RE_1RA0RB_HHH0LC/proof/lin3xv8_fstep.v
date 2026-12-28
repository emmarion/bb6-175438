From L3 Require Import b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand e108_to_xv8_fall e12_to_e12_place
 e21_to_e196_balance e26_to_e34_link e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e83_to_e105_model e89_to_e493_accept e89_to_e701_range
 e9_to_e16_pi.
From BusyCoq Require BB62 TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e9_inv.
Import lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e9_unit lin3e9_inv lin3e83_law lin3e35_wok lin3e92_crossz lin3e20_zone lin3e26_step lin3e30_gen.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require lin3e94_reg lin3e94_trunc lin3e108_l1s.
Import lin3e11_inv lin3e37_lean lin3e92_inv lin3e94_reg lin3e94_trunc lin3b2_rle lin3e108_end lin3e108_l1 lin3e108_l1s lin3xv8_fall.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The nested late head step, for any chain of nested falls (lin3xv8_fall.Fall). *)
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
Definition fallObjE (t : Z) (bs : list N) (Lf : nat) (g : N) (Hq : list N) (R2 : list run) : list run :=
  fallRuns (Pv - 1) 0 (Z.to_N t) bs Lf g Hq R2.
Theorem fall_stepE a n m Gx R R2 Hs bs Lf g Hq lb cf : (4 <= a)%nat -> (a + 2 <= nn + 1)%nat -> (1 <= m)%nat -> S m = n ->
  let i := (i0K ka + (a - 2))%nat in let K := (Pv - 1)%nat in
  expOK i (n + 1) -> (hK ka <= K)%nat ->
  capK ka <= tokJ ka (i + 2) (m + 2) ->
  let t := tokJ ka (i + 2) (m + 3) in
  2 * 4 ^ Z.of_nat (S K) + 27 <= t -> t <= 3 * (UKg K - Z.of_N (RloN K)) + 14 -> (4096 <= Gx)%N ->
  let df := 4 * ((t - 14) / 3) + 12 - Z.of_N Gx in
  0 <= df <= UKg K -> Fall K df Hs bs Lf g Hq ->
  den R 0inf = trailR Hs (den R2 0inf) ->
  TrL ka a n Gx [] R (resS26 lb (chks P0v dv G0v a 1)) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrL ka (a + 2) (m + 1) (L6K ka) [] (fallObjE t bs Lf g Hq R2) lb cf'.
Proof.
  intros Ha Hm2 Hm1 Hmn i K He HhK Hcap t Ht1 Ht2 HGx df W1 W2 ER HI.
  assert (HK7 : (7 <= K)%nat) by (unfold hK in HhK; destruct (Nat.odd ka); lia).
  assert (ER1 : den (trailRuns (lin3e11_inv.gapsOf Pv (skipn (S m) (rzT ka i n)) ++ [Gx]) (runsL ka [] R)) 0inf = trailR [Gx] (trailR Hs (den R2 0inf))).
  { rewrite skipn_all2 by (rewrite rzT_len; lia). cbn [lin3e11_inv.gapsOf map app runsL]. rewrite trailRuns_den, ER. reflexivity. }
  pose proof (climb_step ka nn Hk Hfit a n m K Gx [] R Gx _ bs Lf (lin3e12_ret.trRuns (lin3e12_place.dtr Lf) (lin3e12_ret.endRuns g (trailRuns Hq R2))) lb cf
    Ha Hm2 Hm1 ltac:(clear - Hmn; lia) He HhK ltac:(clear - HK7; lia) Hcap Ht1 Ht2 ER1 (fun _ => HGx)) as Q.
  fold i t in Q. replace (Pv - K - 1)%nat with 0%nat in Q by (clear - HK7; lia). refine (Q _ HI).
  intros s' n' Bs Hs' Hd Eb. apply (fall_shed Bs K s' n' (Gx - 4)%N Hs bs Lf g Hq R2 df ltac:(clear - HK7; lia) Hs'); [| |exact W2];
    unfold df in *; clear - Hd Eb W1 HGx; lia.
Qed.
End Late.
