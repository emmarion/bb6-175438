From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e17_law.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3e16_child lin3s7_blk lin3e15_psi lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e72_join lin3e65_child lin3e84_seq lin3e69_lci lin3e9_unit lin3e17_any lin3e82_word lin3e93_sweep lin3e101_land lin3e116_reach lin3e122_dig lin3e136_gap lin3e196_num lin3e196_root.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma c_zero m : cO (sizeC m) 0 = 7 * Z.of_nat (sizeC m) + 12.
Proof.
  pose proof (memo_seq_closed m) as (_ & HN & HL & _).
  destruct (stats (S m) _ (lev_p (S m) (seqL m) ltac:(lia) HN HL)) as (_ & _ & _ & EK & _).
  rewrite cO0_k. unfold k1, sizeC. rewrite EK. lia.
Qed.
Lemma upper_region P sf : (sf <= 2 * Lp P)%nat ->
  4 ^ Z.of_nat (S P) + 3 + cO P 0 <= UO P t1 sf ->
  exists W, okG W /\ length W = P /\ (1 <= idx W)%N /\
    N.to_nat (stOf P true (idx W)) = sf.
Proof.
  intros Hs H.
  rewrite UO_psi, psiO_cells in H by exact Hs.
  pose proof (lin3e17_law.LpN_Z P) as L. rewrite LpN_eq in L.
  assert (Hc : 0 <= cO P (N.of_nat sf)) by (unfold cO; lia).
  set (r := (N.of_nat sf - LpN P - 1)%N).
  assert (Hr : (1 <= r < LpN P)%N) by (unfold r; rewrite LpN_eq; lia).
  exists (blkN P r). split; [apply blk_okG; lia|]. split; [apply blkN_length|].
  rewrite idx_blkN by lia. split; [lia|].
  change (N.to_nat (r + (LpN P + 1)) = sf). unfold r.
  rewrite LpN_eq. lia.
Qed.
Definition initialC m b : sst := (K1, [0%nat], sizeC m, landing m b).
Theorem child_rep m b X s : Nat.odd m = true -> ChildAt m b X s ->
  exists W n G, Rep (initialC m b) W G /\ okG W /\
    Z.of_nat n + 3 * Z.of_N (stOf (sizeC m) true (idx W)) + 6 = tAS m /\
    s -[tm]->+ cfgS (initialC m b) W (ls 0inf (map N.to_nat (pinchK m) ++ KA))
        n ([S0]^^(N.to_nat G) *> mk6 *> X).
Proof.
  intros H (sf & nf & gf & S1 & U & C & R).
  assert (EP : S (lp (seqL (S m))) = sizeC m) by (unfold sizeC; rewrite lp_S; lia).
  rewrite EP in S1, U, R.
  destruct (landing_bound m b H) as (F & I & _).
  unfold landing in I. pose proof (c_zero m) as E.
  destruct (upper_region _ sf S1 ltac:(lia)) as (W & HG & HL & HW & ES).
  destruct (UO_word _ true W HG HL HW) as (_ & _ & EU & _). rewrite ES, Kc_hb, E in EU.
  exists W,nf,(N.of_nat gf). split.
  - unfold initialC, Rep. split.
    + intro D. rewrite D in HL. unfold sizeC in HL. cbn [length] in HL. lia.
    + split; [exact HL|]. split; [reflexivity|].
      unfold Eh, landing. cbn [hv]. rewrite <- Ew_Ev, HL. lia.
  - split; [exact HG|]. split; [lia|].
    unfold initialC, cfgS. rewrite cfgK_P by discriminate. cbn [kT].
    destruct (regP_phiO _ 0 _ HG HL HW ltac:(lia)) as [ER _].
    change (hbOfh 0) with true in ER. rewrite ER, ES, Nat2N.id. exact R.
Qed.
