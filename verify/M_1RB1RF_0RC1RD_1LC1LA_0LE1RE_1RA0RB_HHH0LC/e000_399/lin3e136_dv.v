From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake lin3e93_sweep lin3e107_cfold lin3s3_vdesc lin3s5_vdesc lin3e133_vlife.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e126_dv lin3e136_gap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cfgK_V Hd W l n r : cfgK KV Hd W l n r = cfgR l n (regV Hd W) (tc (vtail W) *> r).
Proof. reflexivity. Qed.
Lemma cl_V Hd W : hok Hd = true -> W <> [] -> cl KV Hd W = 6 * length W + N.to_nat (cellsW W) + 4 + hc Hd.
Proof. intros HH Hne. unfold cl. cbn [isV kT rin tin]. exact (rl_regV Hd W HH Hne). Qed.
Theorem backoffV h q Iv W G : 2 <= q -> Rep (KV, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G ->
  (Iv + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z ->
  let G' := Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h)) in
  Rep (KV, [0], q - 1, (Iv + 5 * p4 q)%Z) (W0 (q - 1)) (N.of_nat G') /\
  forall l n r, exists X,
    cfgK KV [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK KV [0] (W0 (q - 1)) (ls l [2; X]) 2 ([S0]^^G' *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl KV [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q + 1)%Z /\
    (X + 4) + 2 + cl KV [0] (W0 (q - 1)) + G' = n + cl KV [h] W + N.to_nat G.
Proof.
  intros Hq HR HL HG HB G'.
  destruct (canon_gap KV [h] q Iv W G HR ltac:(cbn [hv]; exact HL) HG) as (Z & c & A & B & C & D & E & R).
  cbn [hv] in D.
  destruct (can_blk Z q A C B) as (rho & EZ & H1 & H2 & E3).
  destruct HR as (Hne & LW & HH & HE). pose proof HH as Hh. cbn [hok] in Hh. apply Nat.leb_le in Hh.
  set (s := sof q h rho). pose proof (sof_le q h rho H2) as Hs. fold s in Hs.
  set (p := q - 1). assert (Eq : q = S p) by (unfold p; lia). assert (Hp : 1 <= p) by lia.
  pose proof (Lp_ge5 p Hp) as H5.
  assert (HZne : Z <> []) by (intro E0; rewrite E0 in C; cbn in C; lia).
  pose proof (level_costV_s p s Hp ltac:(rewrite <- Eq; exact Hs)) as LC. rewrite <- Eq in LC.
  destruct (W0_facts p Hp) as (Hok0 & HL0 & Hne0 & _ & EP0 & EV0).
  assert (EXs : XV q s = regV [h] Z /\ TV q s = vtail Z).
  { unfold XV, TV, s. rewrite (phiVO_sof q h rho Hh H1 H2), EZ. split; reflexivity. }
  assert (EX0 : XV p (2 * Lp p - 2) = regV [0] (W0 p) /\ TV p (2 * Lp p - 2) = vtail (W0 p)).
  { unfold XV, TV. rewrite EP0. split; reflexivity. }
  destruct EXs as [EXa EXb]. destruct EX0 as [EX0a EX0b].
  unfold clV in LC. rewrite EXa, EXb, EX0a, EX0b in LC.
  rewrite (rl_regV [h] Z HH HZne), (rl_regV [0] (W0 p) eq_refl Hne0), C, HL0 in LC. cbn [hc] in LC.
  pose proof (sof_off q h rho) as ES. fold s in ES. pose proof (offh3 q h Hh) as EO.
  fold p in HB, G'. unfold bk in HB, G'. fold p in HB, G'.
  assert (EP4 : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
  rewrite <- Eq in EV0.
  set (b := usedF (FVO q) s s + usedEnd (FVO q) + cV p) in *.
  split.
  - split; [exact Hne0|]. split; [exact HL0|]. split; [reflexivity|].
    unfold Eh. cbn [hv]. rewrite HL0. unfold G'. lia.
  - intros l n r. destruct (R l n r) as (n' & Rn & Qn).
    pose proof (fstepV p s n' (N.to_nat G - c) l r _ _ (cV p) Hp ltac:(rewrite <- Eq; exact Hs) (cV_eq p Hp) ltac:(rewrite <- Eq; fold b; lia)) as Run.
    rewrite <- Eq in Run. fold b in Run.
    exists (6 + 3 * s + n'). split; [|split].
    + eapply evstep_trans; [exact Rn|]. rewrite !cfgK_V. rewrite <- EXa, <- EXb, <- EX0a, <- EX0b.
      replace G' with (N.to_nat G - c - b) by (unfold G'; lia). exact Run.
    + rewrite (cl_V [h] Z HH HZne) in Qn. cbn [hc] in Qn. lia.
    + rewrite (cl_V [h] Z HH HZne) in Qn. rewrite (cl_V [0] (W0 p) eq_refl Hne0). cbn [hc] in *. unfold G'. lia.
Qed.
Theorem death_V h q Iv W G : 2 <= q -> Rep (KV, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G -> (0 <= gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK KV [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Dv *> [S0]^^(Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl KV [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q + 1)%Z.
Proof.
  intros Hq HR HL HG Hg l n r.
  pose proof HR as (_ & _ & HH & _). cbn [hok] in HH. apply Nat.leb_le in HH.
  destruct (gdead_bk h q Iv Hq HH Hg) as (HB & EG).
  destruct (backoffV h q Iv W G Hq HR HL HG HB) as (_ & F).
  destruct (F l n r) as (X & R1 & EX & _).
  exists X. split; [|exact EX].
  eapply evstep_trans; [exact R1|].
  set (p := q - 1) in *. assert (Hp : 1 <= p) by (unfold p; lia).
  destruct (W0_facts p Hp) as (_ & HL0 & Hne0 & _ & EP0 & _).
  rewrite cfgK_V.
  assert (EX0 : regV [0] (W0 p) = XV p (2 * Lp p - 2) /\ vtail (W0 p) = TV p (2 * Lp p - 2)).
  { unfold XV, TV. rewrite EP0. split; reflexivity. }
  destruct EX0 as [EX0a EX0b]. rewrite EX0a, EX0b.
  pose proof (DV_closed p Hp) as ED. unfold clV in ED. rewrite <- EX0a, <- EX0b, (rl_regV [0] (W0 p) eq_refl Hne0), HL0 in ED. cbn [hc] in ED.
  pose proof (cw0_le p Hp) as HC. pose proof (Lp_ge p) as HLp.
  set (g := Z.to_nat (gdead q Iv)).
  replace (Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h))) with (DV p + g) by (unfold g; lia).
  eapply evstep_trans; [exact (Vdesc p Hp (ls l [2; X]) g r)|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l [2; X]) _ (walk_dstkV p Hp) sPO_WdV)|].
  unfold CHr. cbn [ls rs rc]. rewrite (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
