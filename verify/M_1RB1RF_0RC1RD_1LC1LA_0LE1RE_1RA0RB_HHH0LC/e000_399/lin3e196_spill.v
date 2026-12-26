From BusyCoq Require BB62 Helper TM.
From L3 Require lin3t_lang.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3w_episodes lin3d26_debris lin3d27_death lin3d31_death lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e196_entry lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e22_aend lin3e26_step lin3e35_cst lin3e82_word lin3e93_sweep lin3e136_gap lin3m2_ahalf lin3s7_blk.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition costE q (x:Z) :=
  (x + 2*Z.of_nat q + Z.of_N (lin3r20_round.gB q 0) + Z.of_nat (cOv q))%Z.
Definition sent q (x:Z) W n :=
  (x + 2*Z.of_nat q + Z.of_N (cellsW W) + Z.of_nat n)%Z.
Lemma spend q a : a < Lp q ->
 Z.of_nat (usedF (FE q tE) a a + cOv q) = costE q (Ew (blk q a)).
Proof.
  intro H. pose proof (psiE_life q (N.of_nat a) ltac:(rewrite LpN_eq; lia)) as L.
  rewrite usedFN_eq, blkN_eq, Ew_Ev in L. unfold costE. lia.
Qed.
Theorem spill q W G l K n r :
  length W = q -> 1 <= q ->
  (12*Z.of_nat q <= Ew W)%Z ->
  (2 * Ew W + 16 * Z.of_nat q + 4 <= Z.of_nat G)%Z ->
  exists u g, Z.of_nat u = sent q (Ew W) W n /\
    Z.of_nat g = (Z.of_nat G - costE q (Ew W))%Z /\
    cfgR (ls l K) n (chX W) ([S0]^^G *> r) -[tm]->+
    CHr l K (repeat Tp (S (3+u))) (WOv q *> [S0]^^g *> r).
Proof.
  intros L Q E B.
  assert (H : Rep (KE, [],q,(Ew W-Z.of_nat G)%Z) W (N.of_nat G)).
  { split; [intro P; rewrite P in L; cbn in L; lia|].
    split; [exact L|]. split; [reflexivity|]. unfold Eh. cbn [hv]. lia. }
  destruct (canon_gap _ _ _ _ _ _ H ltac:(cbn [hv]; lia) ltac:(lia))
     as (w & c & O & I & M & V & C & R).
  cbn [hv] in V. rewrite !Nat2N.id in R.
  destruct (can_blk w q O M I) as (a & A & _ & D & T).
  pose proof (lin3e35_cst.cellsW_le w) as U. rewrite M in U.
  pose proof (usedF_le4 (FE q tE) a (or_introl eq_refl) ltac:(cbn [maxS]; lia) a (le_n _)) as J.
  pose proof (proj1 (cOv_spec q)) as F.
  assert (G0 : c + (usedF (FE q tE) a a + cOv q) <= G) by lia.
  set (g := G - (c + (usedF (FE q tE) a a + cOv q))).
  destruct (R (ls l K) n r) as (t & Y & X).
  rewrite !cl_P in X by (try discriminate; reflexivity).
  rewrite L, M in X. exists (3*a+t), g.
  split; [unfold sent; lia|]. split.
  - pose proof (spend q a D) as P. rewrite <- A in P. unfold g, costE in *. lia.
  - eapply evstep_progress_trans; [exact Y|].
    rewrite A. replace (G-c) with (usedF (FE q tE) a a + cOv q + g) by (unfold g; lia).
    exact (bc_ovf_x q a l K t g r D).
Qed.
Definition token ka i := fst (lin3e78_old.chk ka i).
Definition bridgeGap ka i :=
  (sent (PbK ka) (strength ka i) (fresh ka i) (3 + token ka i) - 1)%Z.
Definition farGap ka i :=
  (6 * Z.of_nat (Lp (P0K ka)) - 4 - costE (PbK ka) (strength ka i))%Z.
Theorem first_overflow ka i l K r :
  3 <= ka -> i <= i0K ka ->
  exists u g, Z.of_nat u = (bridgeGap ka i + 1)%Z /\ Z.of_nat g = farGap ka i /\
  atFirst ka i (ls l K) r -[tm]->+
    CHr l K (repeat Tp (S (3+u)))
      (WOv (PbK ka) *> [S0]^^g *> trainD (P0K ka - 1) r).
Proof.
  intros H I. destruct (fresh_E ka i H I) as [L E].
  destruct (fresh_bounds ka i H I) as [A B].
  destruct (spill (PbK ka) (fresh ka i) (6*Lp (P0K ka)-4) l K
    (3+token ka i) (trainD (P0K ka - 1) r) L ltac:(unfold PbK; lia)
    ltac:(lia) ltac:(lia)) as (u & g & U & G & R).
  exists u,g. split; [unfold bridgeGap; rewrite E in U; lia|].
  split; [unfold farGap; rewrite E in G; lia|exact R].
Qed.
Definition second ka i l r :=
 cfgR l (3+token ka (S i)) (chX (fresh ka (S i)))
  ([S0]^^(Z.to_nat (bridgeGap ka i)) *> WOv (PbK ka) *>
   [S0]^^(Z.to_nat (farGap ka i)) *> trainD (P0K ka - 1) r).
Theorem two_chunks ka i l r : 3 <= ka -> i <= i0K ka ->
 CHr (resN l [lin3e78_old.chk ka i; lin3e78_old.chk ka (S i)])
   (dstk (Mdeath (P0K ka) 2)) (repeat Tp 7) r -[tm]->+ second ka i l r /\
 (0 <= bridgeGap ka i /\ 0 <= farGap ka i)%Z.
Proof.
  intros H I.
  destruct (first_overflow ka i (base l (token ka (S i))) (chK (snd (lin3e78_old.chk ka (S i)))) r H I)
     as (u & g & U & G & R).
  assert (P : 1 <= u).
  { unfold bridgeGap, sent in U. pose proof (fresh_bounds ka i H I). lia. }
  split; [|lia].
  eapply progress_trans; [apply (open_chunk ka i)|].
  eapply progress_trans; [exact R|].
  eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) [] (repeat Tp (S (3+u))) _
      (Forall_nil _) eq_refl)|].
  change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
  replace (3+u) with (4+Z.to_nat (bridgeGap ka i)) by lia.
  rewrite lin3t_lang.zeros_split. unfold second.
  replace (Z.to_nat (farGap ka i)) with g by lia. apply thaw. apply birth.
Qed.
Definition pairAt m (irr:bool) L gd R :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  second ka i (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))))
    (DdE *> [S0]^^gd *> R).
Theorem pair_death m b irr gd R : exists L,
  DthAt m b irr gd R -[tm]->+ pairAt m irr L gd R.
Proof.
  destruct (DthAt_cnt m b irr gd R) as [L E]. exists L. rewrite E.
  unfold pairAt. cbv zeta.
  assert (H : 2 <= cntA m irr).
  { pose proof (kL_ge m). unfold cntA. destruct (Nat.even m), irr; lia. }
  destruct (cntA m irr) as [|[|n]]; try lia. replace (S (S n) - 2) with n by lia.
  cbn [seq List.map].
  exact (proj1 (two_chunks (S m + 2) (if irr then 1 else 0)
    (resN L (List.map (lin3e78_old.chk (S m + 2)) (seq (S (S (if irr then 1 else 0))) n)))
    _ ltac:(lia) ltac:(unfold i0K; destruct irr; lia))).
Qed.
