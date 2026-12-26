From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c4_gap lin3e58_eb lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e82_word lin3e51_wakef lin3e93_sweep lin3e107_cfold lin3e52_even.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e136_dv.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cwx (q : nat) : Z := Z.of_N (cellsW (blk q (Lp q - 1))).
Definition gfrz (q : nat) (Iv : Z) : Z := (- Iv - 2 * Z.of_nat q - 4 - cwx q)%Z.
Theorem freeze_P k q Iv W G : k <> KV -> 2 <= q -> Rep (k, [], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G)%Z -> 12 * q <= N.to_nat G -> (0 <= gfrz q Iv)%Z ->
  forall l K n r, exists Zc,
    cfgK k [] W (ls l K) n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB (q - 1) (tc (kT k) *> [S0]^^(Z.to_nat (gfrz q Iv)) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + cl k [] W) + Iv + Z.of_N G - 4 * Z.of_nat q - 4 - Z.of_nat (tlen (kT k)))%Z.
Proof.
  intros Hk Hq HR HL HG Hg l K n r.
  destruct (canon_gap k [] q Iv W G HR ltac:(cbn [hv]; lia) HG) as (Z & c & A & B & C & D & E & R).
  cbn [hv] in D.
  destruct (can_blk Z q A C B) as (rho & EZ & H1 & H2 & E3).
  pose proof (kT_ok k) as HT. set (T := kT k) in *.
  set (F := FE q T). assert (HF : famOK F) by exact HT.
  assert (Hs : rho <= maxS F) by (cbn [maxS F]; lia).
  pose proof (usedF_eq F rho rho HF Hs (le_n _)) as U. rewrite Nat.sub_diag in U.
  destruct (phiF_end F HF) as [c0 Hc0]. pose proof (roundT_c _ _ _ _ _ Hc0) as UE. fold (usedEnd F) in UE.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C2.
  unfold cellsF, encF in U. cbn [F phiF endF fst snd] in U, C2.
  assert (EPs : enc (phiE q rho) = regP [] Z) by (rewrite EZ; reflexivity).
  rewrite EPs, (rl_regP [] Z eq_refl), C in U. cbn [hc] in U.
  set (wx := blk q (Lp q - 1)) in *.
  assert (Ex : rl (enc (3 :: dg wx ++ [0])) = 6 * q + N.to_nat (cellsW wx) + 9).
  { pose proof (rl_regP [] wx eq_refl) as RX. unfold regP in RX. cbn [app hc] in RX. assert (BL : length wx = q) by apply blk_len. rewrite BL in RX.
    rewrite !rl_enc in *. cbn [dsum length] in *. lia. }
  rewrite Ex in C2.
  destruct (R (ls l K) n r) as (n' & Rn & Qn).
  rewrite (cl_P k [] Z Hk eq_refl), C in Qn. cbn [hc] in Qn. fold T in Qn.
  assert (Hneed : usedF F rho rho + usedEnd F <= N.to_nat G - c) by (unfold gfrz, cwx in Hg; fold wx in Hg; lia).
  pose proof (lin3c4_gap.gap_ovf_debris q T rho (N.to_nat G - c) l K n' r HT ltac:(lia) Hneed) as RO.
  exists (S (3 * S rho + n')). split.
  - eapply evstep_progress_trans; [exact Rn|]. rewrite cfgK_P by exact Hk. fold T. rewrite <- EPs.
    replace (Z.to_nat (gfrz q Iv)) with (N.to_nat G - c - usedF (FE q T) rho rho - usedEnd (FE q T))
      by (fold F; unfold gfrz, cwx; fold wx; lia).
    replace q with (S (q - 1)) at 5 by lia.
    rewrite <- (lin3e58_eb.wov_fzB (q - 1) _ ltac:(lia)). replace (S (q - 1)) with q by lia. exact RO.
  - fold T. lia.
Qed.
Theorem freeze_V q Iv W G : 1 <= q -> Rep (KV, [], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G)%Z -> 12 * q <= N.to_nat G -> (0 <= gfrz q Iv)%Z ->
  forall l K n r, exists Zc,
    cfgK KV [] W (ls l K) n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (lin3e52_even.fzV q ([S0]^^(Z.to_nat (gfrz q Iv)) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + cl KV [] W) + Iv + Z.of_N G - 4 * Z.of_nat q)%Z.
Proof.
  intros Hq HR HL HG Hg l K n r.
  destruct (canon_gap KV [] q Iv W G HR ltac:(cbn [hv]; lia) HG) as (Z & c & A & B & C & D & E & R).
  cbn [hv] in D.
  destruct (can_blk Z q A C B) as (rho & EZ & H1 & H2 & E3).
  assert (HZne : Z <> []) by (intro E0; rewrite E0 in C; cbn in C; lia).
  set (F := FVE q). assert (HF : famOK F) by exact Hq.
  assert (Hs : rho <= maxS F) by (cbn [maxS F]; lia).
  pose proof (usedF_eq F rho rho HF Hs (le_n _)) as U. rewrite Nat.sub_diag in U.
  destruct (phiF_end F HF) as [c0 Hc0]. pose proof (roundT_c _ _ _ _ _ Hc0) as UE. fold (usedEnd F) in UE.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C2.
  unfold cellsF, encF in U. cbn [F phiF endF fst snd] in U, C2. unfold phiVE in U, C2. cbn [fst snd] in U, C2.
  assert (EPs : enc (vbody [] (blk q rho)) = regV [] Z /\ vtail (blk q rho) = vtail Z) by (rewrite EZ; split; reflexivity).
  destruct EPs as [EPa EPb].
  rewrite EPa, EPb, (rl_regV [] Z eq_refl HZne), C in U. cbn [hc] in U.
  set (wx := blk q (Lp q - 1)) in *.
  assert (Hwx : wx <> []) by (intro E0; pose proof (blk_len q (Lp q - 1)) as BL; fold wx in BL; rewrite E0 in BL; cbn in BL; lia).
  assert (Ex : rl (enc (vbodyc true [] wx)) + tlen (vtail wx) = 6 * q + N.to_nat (cellsW wx) + 5).
  { pose proof (rl_regV [] wx eq_refl Hwx) as RX. unfold regV, vbody in RX. cbn [app hc] in RX. assert (BL : length wx = q) by apply blk_len. rewrite BL in RX.
    unfold vbodyc. change (addLast true [2]) with [3]. cbn [app]. rewrite !rl_enc in *. cbn [dsum length] in *. lia. }
  destruct (R (ls l K) n r) as (n' & Rn & Qn).
  rewrite (cl_V [] Z eq_refl HZne), C in Qn. cbn [hc] in Qn.
  assert (Hneed : usedF F rho rho + usedEnd F <= N.to_nat G - c) by (unfold gfrz, cwx in Hg; fold wx in Hg; lia).
  destruct (lin3c4_gap.gap_end F rho (N.to_nat G - c) (ls l K) n' r HF Hs Hneed) as (t & _ & RE).
  apply without_counter in RE. unfold lin3c4_gap.phiX, lin3c4_gap.phiT in RE. cbn [F phiF endF fst snd] in RE. unfold phiVE in RE. cbn [fst snd] in RE.
  exists (S (3 * S rho + n')). split.
  - eapply evstep_progress_trans; [exact Rn|]. rewrite cfgK_V. rewrite <- EPa, <- EPb.
    eapply evstep_progress_trans; [exact RE|].
    replace (Z.to_nat (gfrz q Iv)) with (N.to_nat G - c - usedF (FVE q) rho rho - usedEnd (FVE q))
      by (fold F; unfold gfrz, cwx; fold wx; lia).
    exact (lin3c4_gap.ovf_pp_wipe' l K (3 * S rho + n') _ _).
  - lia.
Qed.
