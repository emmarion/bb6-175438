(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c1_to_s8_bor c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb
 e108_to_xv8_fall e126_to_e133_vlife e12_to_e12_place e15_to_e17_bval e17_to_e54_endl e50_to_e54_e3end e50_to_e87_run e51_to_e107_sweep e51_to_z07_low
 e54_to_e90_res e61_to_e112_gap e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count s_frame_to_shed.
From L3 Require lin3e126_frz2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e136_gap.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3s7_blk lin3e15_psi lin3e17_any lin3e82_word
 lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3c1_entry lin3e51_blife lin3e51_wake lin3e93_sweep lin3e107_cons lin3e107_cfold lin3s3_fdesc.
Lemma canon_gap k Hd q Iv W G : Rep (k, Hd, q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + hv Hd * p4 (S q))%Z -> 12 * q <= N.to_nat G ->
  exists Z c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Ew Z = Iv + Z.of_N G + hv Hd * p4 (S q) - Z.of_nat c)%Z /\ c <= 12 * q /\
    forall l n r, exists n', cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd Z l n' ([S0]^^(N.to_nat G - c) *> r) /\
      n' + cl k Hd Z = n + cl k Hd W + c.
Proof.
  intros (Hne & LW & HH & HE) HL HG. rewrite p4_eq in *.
  assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite LW; lia).
  assert (HE12 : (12 * Z.of_nat (length W) <= Ew W)%Z) by (rewrite LW; lia).
  destruct (norm_run (isV k) (kT k) Hd W 0inf 0 0inf HH (inOK_k k W Hne) Hne HE12) as (_ & A & B & C & D & E & F & _).
  set (t := tnorm (3 * length W) W) in *. set (Zf := itw t W) in *.
  exists Zf, (ckW W Zf). split; [exact A|]. split; [exact B|]. split; [lia|]. split; [lia|]. split; [lia|].
  assert (RR : forall l n r, cfgK k Hd W l n ([S0]^^(ckW W Zf) *> r) -[tm]->* cfgK k Hd Zf l (3 * t + n) r).
  { intros l n r. exact (proj1 (norm_run (isV k) (kT k) Hd W l n r HH (inOK_k k W Hne) Hne HE12)). }
  intros l n r. exists (3 * t + n). split.
  - replace (N.to_nat G) with (ckW W Zf + (N.to_nat G - ckW W Zf)) at 1 by lia. rewrite zeros_add. apply RR.
  - pose proof (conserve_K k Hd W n ([S0]^^(ckW W Zf)) k Hd Zf (3 * t + n) [] (fun l0 r0 => RR l0 n r0)) as CQ.
    rewrite len_p1 in CQ. cbn [length] in CQ. lia.
Qed.
Definition sof (q h rho : nat) : nat := if h =? 0 then rho + Lp q + 1 else rho + 1.
Lemma sof_le q h rho : rho < Lp q -> sof q h rho <= 2 * Lp q.
Proof. unfold sof. destruct (h =? 0); lia. Qed.
Lemma phiO_sof q h rho : h <= 1 -> 1 <= rho -> rho < Lp q -> phiO q (sof q h rho) = (2 :: [h]) ++ dg (blk q rho) ++ [0].
Proof.
  intros Hh H1 H2. unfold phiO, sof. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb].
  - replace (rho + Lp q + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (rho + Lp q + 1 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (rho + Lp q + 1 - Lp q - 1) with rho by lia. reflexivity.
  - replace (rho + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (rho + 1 <=? Lp q) with true by (symmetry; apply Nat.leb_le; lia).
    replace (rho + 1 - 1) with rho by lia. reflexivity.
Qed.
Lemma phiVO_sof q h rho : h <= 1 -> 1 <= rho -> rho < Lp q -> phiVO q (sof q h rho) = (vbody [h] (blk q rho), vtail (blk q rho)).
Proof.
  intros Hh H1 H2. unfold phiVO, phiVO_hw, sof. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb].
  - replace (rho + Lp q + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (rho + Lp q + 1 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (rho + Lp q + 1 - Lp q - 1) with rho by lia. reflexivity.
  - replace (rho + 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (rho + 1 <=? Lp q) with true by (symmetry; apply Nat.leb_le; lia).
    replace (rho + 1 - 1) with rho by lia. reflexivity.
Qed.
Lemma can_blk Z q : okG Z -> length Z = q -> (1 <= idx Z)%N ->
  exists rho, Z = blk q rho /\ 1 <= rho /\ rho < Lp q /\ (3 * Z.of_nat rho = Ew Z + Z.of_N (cellsW Z) + 2 * Z.of_nat q)%Z.
Proof.
  intros HZ HL HI. destruct (okG_blk Z HZ) as (Hf & Hlt & Hb). rewrite HL in Hlt, Hb. rewrite LpN_eq in Hlt.
  exists (N.to_nat (idx Z)). split; [rewrite <- blkN_eq, N2Nat.id; symmetry; exact Hb|]. split; [lia|]. split; [lia|].
  pose proof (idx3 Z Hf) as E3. rewrite Ew_Ev, HL in E3. lia.
Qed.
Lemma p4_Lp q : p4 (S q) = (3 * Z.of_nat (Lp q) + 1)%Z.
Proof. rewrite p4_eq. pose proof (lin3e9_unit.pow4_Lp q) as E. rewrite LpN_eq in E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow in E. lia. Qed.
Definition W0 (p : nat) : list ps := blk p (Lp p - 3).
Lemma W0_facts p : 1 <= p -> okG (W0 p) /\ length (W0 p) = p /\ W0 p <> [] /\
  phiO p (2 * Lp p - 2) = (2 :: [0]) ++ dg (W0 p) ++ [0] /\ phiVO p (2 * Lp p - 2) = (vbody [0] (W0 p), vtail (W0 p)) /\
  (Ew (W0 p) + Z.of_N (cellsW (W0 p)) = p4 (S p) - 2 * Z.of_nat p - 10)%Z.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5. unfold W0.
  assert (HN : (N.of_nat (Lp p - 3) < LpN p)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk p (Lp p - 3))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  assert (HL : length (blk p (Lp p - 3)) = p) by apply blk_len.
  split; [exact Hok|]. split; [exact HL|]. split; [intro E; rewrite E in HL; cbn in HL; lia|].
  pose proof (phiO_sof p 0 (Lp p - 3) ltac:(lia) ltac:(lia) ltac:(lia)) as E1.
  pose proof (phiVO_sof p 0 (Lp p - 3) ltac:(lia) ltac:(lia) ltac:(lia)) as E2.
  unfold sof in E1, E2. cbn [Nat.eqb] in E1, E2. replace (Lp p - 3 + Lp p + 1) with (2 * Lp p - 2) in E1, E2 by lia.
  split; [exact E1|]. split; [exact E2|].
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3. rewrite Ew_Ev, HL in E3.
  rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. rewrite p4_Lp. lia.
Qed.
Lemma level_cost_T T q s c : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) T = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), T, c) ->
  usedF (FO q T) s s + usedEnd (FO q T) + c + clO q s = 3 * s + 12 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros HT Hq Hs HR.
  assert (HF : famOK (FO q T)) by exact HT.
  pose proof (usedF_eq (FO q T) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q T)) as C2.
  assert (UE : usedEnd (FO q T) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Definition offh (q h : nat) : Z := if h =? 0 then Z.of_nat (Lp q) + 1 else 1.
Definition bk (q h : nat) : Z := 3 * offh q h - Z.of_nat h + 2 * Z.of_nat q + 6 + Z.of_N (cellsW (W0 (q - 1))).
Lemma sof_off q h rho : Z.of_nat (sof q h rho) = (Z.of_nat rho + offh q h)%Z.
Proof. unfold sof, offh. destruct (h =? 0); lia. Qed.
Lemma offh3 q h : h <= 1 -> (3 * offh q h - Z.of_nat h = (1 - Z.of_nat h) * p4 (S q) + 2)%Z.
Proof. intro Hh. rewrite p4_Lp. unfold offh. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb]; lia. Qed.
Lemma kT_ok k : kT k = tE \/ kT k = t1.
Proof. destruct k; cbn; auto. Qed.
Lemma cfgK_P k Hd W l n r : k <> KV -> cfgK k Hd W l n r = cfgR l n (regP Hd W) (tc (kT k) *> r).
Proof. intro Hk. destruct k; [reflexivity|reflexivity|congruence]. Qed.
Lemma cl_P k Hd W : k <> KV -> hok Hd = true -> cl k Hd W = 6 * length W + N.to_nat (cellsW W) + 8 + hc Hd + tlen (kT k).
Proof. intros Hk HH. unfold cl. destruct k; [| |congruence]; cbn [isV kT rin tin]; rewrite (rl_regP Hd W HH); reflexivity. Qed.
Theorem backoff k h q Iv W G : k <> KV -> 2 <= q -> Rep (k, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G ->
  (Iv + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z ->
  let G' := Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h)) in
  Rep (k, [0], q - 1, (Iv + 5 * p4 q)%Z) (W0 (q - 1)) (N.of_nat G') /\
  forall l n r, exists X,
    cfgK k [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k [0] (W0 (q - 1)) (ls l [2; X]) 2 ([S0]^^G' *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl k [h] W) + Iv + Z.of_N G + (1 - Z.of_nat h) * p4 (S q) + Z.of_nat h * p4 (S q) - 4 * Z.of_nat q - 3 - Z.of_nat (tlen (kT k)))%Z /\
    (X + 4) + 2 + cl k [0] (W0 (q - 1)) + G' = n + cl k [h] W + N.to_nat G.
Proof.
  intros Hk Hq HR HL HG HB G'.
  destruct (canon_gap k [h] q Iv W G HR ltac:(cbn [hv]; exact HL) HG) as (Z & c & A & B & C & D & E & R).
  cbn [hv] in D.
  destruct (can_blk Z q A C B) as (rho & EZ & H1 & H2 & E3).
  destruct HR as (Hne & LW & HH & HE). pose proof HH as Hh. cbn [hok] in Hh. apply Nat.leb_le in Hh.
  pose proof (kT_ok k) as HT. set (T := kT k) in *.
  set (s := sof q h rho). pose proof (sof_le q h rho H2) as Hs. fold s in Hs.
  pose proof (Lp_ge5 (q - 1) ltac:(clear - Hq;lia)) as H5.
  destruct (conjO (q - 1) (2 * Lp (q - 1) - 1) T HT ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp (q - 1) - 1 - 1) with (2 * Lp (q - 1) - 2) in Hc1 by lia.
  pose proof (level_cost_T T q s c1 HT Hq Hs Hc1) as LC.
  destruct (W0_facts (q - 1) ltac:(lia)) as (Hok0 & HL0 & Hne0 & EP0 & _ & EV0).
  assert (EPs : enc (phiO q s) = regP [h] Z) by (unfold s; rewrite (phiO_sof q h rho Hh H1 H2), EZ; reflexivity).
  assert (EP0' : enc (phiO (q - 1) (2 * Lp (q - 1) - 2)) = regP [0] (W0 (q - 1))) by (rewrite EP0; reflexivity).
  unfold clO in LC. rewrite EPs, EP0' in LC. rewrite (rl_regP [h] Z HH), (rl_regP [0] (W0 (q - 1)) eq_refl), C, HL0 in LC. cbn [hc] in LC.
  pose proof (sof_off q h rho) as ES. fold s in ES. pose proof (offh3 q h Hh) as EO.
  replace (S (q - 1)) with q in EV0 by lia.
  set (b := usedF (FO q T) s s + usedEnd (FO q T) + c1) in *.
  assert (Eb : (Z.of_nat b = Ew Z + bk q h)%Z) by (unfold bk; clear - Hq E3 LC ES;lia).
  split.
  - split; [exact Hne0|]. split; [exact HL0|]. split; [reflexivity|].
    assert (EP4 : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
    unfold Eh. cbn [hv]. rewrite HL0. unfold G', bk. clear - E3 EO EP4 ES EV0 Eb HB Hq LC b s;lia.
  - intros l n r. destruct (R l n r) as (n' & Rn & Qn).
    destruct (fstep q T s n' (N.to_nat G - c) l r _ _ c1 HT Hq Hs Hc1 ltac:(fold b; lia)) as (_ & _ & Run). fold b in Run.
    exists (6 + 3 * s + n'). split; [|split].
    + eapply evstep_trans; [exact Rn|]. rewrite !cfgK_P by exact Hk. fold T. rewrite <- EPs, <- EP0'.
      replace G' with (N.to_nat G - c - b) by (unfold G'; (clear - D Eb Hq b;lia)). exact Run.
    + rewrite (cl_P k [h] Z Hk HH) in Qn. cbn [hc] in Qn. fold T in Qn. fold T. lia.
    + rewrite (cl_P k [h] Z Hk HH) in Qn. rewrite (cl_P k [0] (W0 (q - 1)) Hk eq_refl). cbn [hc] in *. fold T in Qn. fold T. unfold G'. lia.
Qed.
Definition gdead (q : nat) (Iv : Z) : Z := (- Iv - p4 (S q) - 8 * Z.of_nat (Lp (q - 1)) - 8)%Z.
Lemma cw0_le p : 1 <= p -> (Z.of_N (cellsW (W0 p)) <= 3 * Z.of_nat p)%Z.
Proof. intro Hp. destruct (W0_facts p Hp) as (_ & HL & _). pose proof (lin3e88_pure.cellsW_le (W0 p)) as H. rewrite HL in H. lia. Qed.
Lemma gdead_bk h q Iv : 2 <= q -> h <= 1 -> (0 <= gdead q Iv)%Z ->
  (Iv + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z /\
  (- (Iv + Z.of_nat h * p4 (S q) + bk q h) = gdead q Iv + 8 * Z.of_nat (Lp (q - 1)) - 2 * Z.of_nat (q - 1) - 2 - Z.of_N (cellsW (W0 (q - 1))))%Z.
Proof.
  intros Hq Hh Hg. pose proof (offh3 q h Hh) as EO. pose proof (cw0_le (q - 1) ltac:(lia)) as HC. pose proof (Lp_ge (q - 1)) as HLp.
  unfold gdead, bk in *. split; (clear - EO HC HLp Hg Hq;lia).
Qed.
Theorem death_E h q Iv W G : 2 <= q -> Rep (KE, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G -> (0 <= gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK KE [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Db *> [S0]^^(Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl KE [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q - 3)%Z.
Proof.
  intros Hq HR HL HG Hg l n r.
  pose proof HR as (_ & _ & HH & _). cbn [hok] in HH. apply Nat.leb_le in HH.
  destruct (gdead_bk h q Iv Hq HH Hg) as (HB & EG).
  destruct (backoff KE h q Iv W G ltac:(discriminate) Hq HR HL HG HB) as (_ & F).
  destruct (F l n r) as (X & R1 & EX & _). cbn [kT tlen tc length] in EX.
  exists X. split; [|lia].
  eapply evstep_trans; [exact R1|].
  set (p := q - 1) in *. assert (Hp : 1 <= p) by (unfold p; lia).
  destruct (W0_facts p Hp) as (_ & HL0 & _ & EP0 & _).
  rewrite cfgK_P by discriminate. cbn [kT].
  assert (EP0' : regP [0] (W0 p) = enc (phiO p (2 * Lp p - 2))) by (rewrite EP0; reflexivity).
  rewrite EP0'.
  set (D := 8 * Lp p + 4 * p + 9 - clO p (2 * Lp p - 2)).
  assert (Ecl : clO p (2 * Lp p - 2) = 6 * p + N.to_nat (cellsW (W0 p)) + 11).
  { unfold clO. rewrite <- EP0', (rl_regP [0] (W0 p) eq_refl), HL0. cbn [hc]. lia. }
  pose proof (cw0_le p Hp) as HC. pose proof (Lp_ge p) as HLp.
  set (g := Z.to_nat (gdead q Iv)).
  replace (Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h))) with (D + g) by (unfold D, g; lia).
  eapply evstep_trans; [exact (Bdesc p Hp (ls l [2; X]) D g r ltac:(unfold D; lia))|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l [2; X]) _ (walk_dstk p) (ex_intro _ [] (or_introl eq_refl)))|].
  unfold CHr. cbn [ls rs rc]. rewrite rs_wtl. apply evstep_refl.
Qed.
End lin3e136_gap.

Module lin3e136_d1.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp
 lin3m1_shed lin3d44_partial lin3s7_blk lin3e9_inv lin3e12_place lin3e82_word lin3e93_sweep lin3e107_cfold lin3e136_gap.
Lemma UKg_W0 p : 1 <= p -> (lin3e108_end.UKg p = 8 * Z.of_nat (Lp p) - 2 * Z.of_nat p - 2 - Z.of_N (cellsW (W0 p)))%Z.
Proof.
  intro Hp. rewrite (lin3e108_end.UKg_gen p Hp). unfold lin3e9_inv.kap, W0. rewrite LpN_eq.
  replace (N.of_nat (Lp p) - 3)%N with (N.of_nat (Lp p - 3)) by lia. rewrite blkN_eq. lia.
Qed.
Theorem death_1 h q Iv W G : 2 <= q -> Rep (K1, [h], q, Iv) W G ->
  (12 * Z.of_nat q <= Iv + Z.of_N G + Z.of_nat h * p4 (S q))%Z -> 12 * q <= N.to_nat G -> (0 <= gdead q Iv)%Z ->
  forall l n r, exists X,
    cfgK K1 [h] W l n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    ls l [2; X] {{C}}> [S1] *> [S0]^^(6 * Lp (q - 1) + 2) *>
      trainR (dtr (q - 1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(Z.to_nat (gdead q Iv)) *> r) /\
    (Z.of_nat X = Z.of_nat (n + cl K1 [h] W) + Iv + Z.of_N G + p4 (S q) - 4 * Z.of_nat q - 4)%Z.
Proof.
  intros Hq HR HL HG Hg l n r.
  pose proof HR as (_ & _ & HH & _). cbn [hok] in HH. apply Nat.leb_le in HH.
  destruct (gdead_bk h q Iv Hq HH Hg) as (HB & EG).
  destruct (backoff K1 h q Iv W G ltac:(discriminate) Hq HR HL HG HB) as (_ & F).
  destruct (F l n r) as (X & R1 & EX & _). cbn [kT tlen tc length] in EX.
  exists X. split; [|lia].
  eapply evstep_progress_trans; [exact R1|].
  set (P := q - 1) in *. assert (HP : 1 <= P) by (unfold P; lia).
  destruct (W0_facts P HP) as (_ & HL0 & _ & EP0 & _).
  rewrite cfgK_P by discriminate. cbn [kT].
  assert (EP0' : regP [0] (W0 P) = enc (phiO P (2 * Lp P - 2))) by (rewrite EP0; reflexivity).
  rewrite EP0'.
  pose proof (UKg_W0 P HP) as EU. unfold lin3e108_end.UKg in EU.
  set (G' := Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h))) in *.
  set (lb := ls l [2; X]).
  pose proof (train_free_x P (Z.of_nat G' - Uout P) G' lb [] [] 2 r HP (Forall_nil _) ltac:(lia) ltac:(unfold G'; lia)) as T.
  change (fresh P) with (2 * Lp P - 2) in T. cbn [app] in T.
  change (ls lb []) with lb in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd P HP) in T.
  change (fw [] (repeat Tp (S (6 * Lp P - 1)))) with (repeat Tp (S (6 * Lp P - 1))) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite !rs_rep in T. fold (dtr P) in T.
  pose proof (Lp_pos P) as HLp.
  replace (S (6 * Lp P - 1)) with (6 * Lp P) in T by lia.
  replace (Z.to_nat (Z.of_nat G' - Uout P - Kd P)) with (Z.to_nat (gdead q Iv)) in T by (unfold G'; lia).
  replace ([S1; S0] *> [S0] ^^ (6 * Lp P) *> [S0] *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (gdead q Iv) *> r))
    with ([S1] *> [S0] ^^ (6 * Lp P + 2) *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (gdead q Iv) *> r)) in T.
  { exact T. }
  rewrite zeros_r. replace (6 * Lp P + 2) with (S (S (6 * Lp P))) by lia. reflexivity.
Qed.
End lin3e136_d1.

Module lin3e201_wake.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp
 lin3m1_shed lin3s7_blk lin3e12_place lin3e82_word lin3e136_gap lin3d14_kappa lin3d18_frame lin3e101_hand lin3e51_vb lin3d26_debris.
Lemma spent P Y N g l r :
 2<=P -> Tp::T1::Y=enc (phiO P (2*Lp P-2)) ->
 N+rl (Tp::T1::Y)=8*Lp P+4*P+9 ->
 CBr (base l 2) [3] Y (tc t1 *> [S0]^^(N+g) *> r) -[tm]->*
 cfgR l (6*Lp P-7) (enc (phiO P 0)) (tc t1 *> [S0]^^(Z.to_nat (Kd P)+g) *> r).
Proof.
 intros HP EY HN. pose proof (lin3c1_entry.Lp_ge5 P ltac:(lia)) as HL.
 destruct (UO_step P t1 (2*Lp P-2) (or_intror eq_refl) ltac:(lia)) as (c & E & _ & C).
 rewrite <- EY in C.
 destruct (W0_facts P ltac:(lia)) as (_ & HL0 & _ & EP0 & _).
 assert (Ecl : rl (enc (phiO P (2 * Lp P - 2))) = 6 * P + N.to_nat (cellsW (W0 P)) + 11).
 { assert (EP0' : regP [0] (W0 P) = enc (phiO P (2 * Lp P - 2))) by (rewrite EP0; reflexivity).
   rewrite <- EP0', (rl_regP [0] (W0 P) eq_refl), HL0. cbn [hc]. lia. }
 rewrite EY,Ecl in HN.
 pose proof (lin3e136_d1.UKg_W0 P ltac:(lia)) as K. unfold lin3e108_end.UKg,Uout in K.
 destruct (jump_UO P (2*Lp P-2-1) 0 (Z.to_nat (Kd P)+g) l 2 r ltac:(lia) ltac:(lia))
    as (D & F & R).
 rewrite UO_zero in F. pose proof (Kd_nonneg P).
 replace (N+g) with (c+(D+(Z.to_nat (Kd P)+g))) by lia. rewrite zeros_add.
 eapply evstep_trans;[exact (lin3c1_entry.after_gadget (base l 2) Y t1 _ t1 c _ C)|].
 replace (6*Lp P-7) with (3*(2*Lp P-2-1-0)+2) by lia. exact R.
Qed.
Lemma shed_short p l n g r : 1<=p ->
 cfgR l n (enc (phiO (S p) 0)) (tc t1 *> [S0]^^(Z.to_nat (Kd (S p))+g) *> r) -[tm]->+
 lin3w_wipe.CHr l (dstk ((3+n)::Mdeath p 2)) (repeat Tp 7) (Ddeath *> [S0]^^g *> r).
Proof.
 intro H. pose proof (Kd_nonneg p).
 assert (HK:(Kd (S p)=Kturn p+Kd p)%Z) by (destruct p;[lia|reflexivity]).
 pose proof (UO_nonneg p t1 (2*Lp p-2) (or_intror eq_refl) ltac:(lia)) as O. fold (Uout p) in O.
 set (G:=Z.to_nat (Uout p+Kd p)+g).
 destruct (shed_margin p t1 G l n r (or_intror eq_refl) H) as (c & J & C).
 assert (E:(Z.of_nat c=Kturn p-Uout p)%Z) by (unfold Uout,UO,Kturn,muZ in *;lia).
 replace (Z.to_nat (Kd (S p))+g) with (c+G) by (unfold G;lia).
 destruct (death_casc_exact p H (lin3s_shed.shed_base l (3+n)) 2 G r ltac:(unfold G;lia))
  as (b & F & R). replace b with g in R by (unfold G in F;lia).
 rewrite shed_base_ls, CHr_ls in R.
 exact (progress_trans _ _ _ _ J R).
Qed.
Lemma fw_back D m : D<>[] ->
 fw (stk D) (repeat Tp (S m)) = enc (inc_head D) ++ repeat Tp m.
Proof.
 intros A. unfold fw. apply lin3d0_closure.fw_walk.
 rewrite walk_stk by (try exact A;reflexivity). reflexivity.
Qed.
Definition back1 p g r := trainR (dtr p) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Lemma stack1 P Y N g D l m r :
 2<=P -> Tp::T1::Y=enc (phiO P (2*Lp P-2)) ->
 N+rl (Tp::T1::Y)=8*Lp P+4*P+9 -> D<>[] ->
 CBr (base l m) (stk (D++[0])) [] ([S1] *> rs (T1::Y) ([S1] *> [S0]^^(N+g) *> r)) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp P-3) *> back1 P g r).
Proof.
 intros HP EY HN HD. rewrite stk_snoc. change (0+2) with 2.
 eapply evstep_trans;[apply wake1_r|].
 eapply evstep_trans;[exact (spent P Y N g _ r HP EY HN)|].
 destruct P as [|p]; [lia|].
 eapply evstep_trans;[apply progress_evstep;apply shed_short;lia|].
 rewrite CHr_ls. rewrite <- (app_nil_r (stk D)).
 assert (K:Forall (le 2) (stk D)).
 { unfold stk. apply Forall_rev,Forall_forall. intros x Hx. apply in_map_iff in Hx.
   destruct Hx as (y & <- & _). lia. }
 eapply evstep_trans;[exact (walk_top_dstk_x [] _ _ _ [] _ _ _ (Forall_nil _) K startsPO_7)|].
 rewrite (fw_back _ _ HD). change (tl0 (fw [] (repeat Tp 7))) with (repeat Tp 6).
 rewrite rs_app, !rs_rep, zeros_r.
 pose proof (lin3c1_entry.Lp_ge5 (S p) ltac:(lia)).
 replace (S (3+(6*Lp (S p)-7))) with (6*Lp (S p)-3) by lia.
 unfold back1,dtr. destruct p; [lia|]. apply evstep_refl.
Qed.
End lin3e201_wake.

Module lin3e203_train.
Import lin3r_rules lin3t_round lin3d25_train lin3d28_dd lin3e17_any lin3e48_abse lin3e82_word lin3e86_obj lin3e88_pure lin3e51_wake lin3e90_inv
 lin3e93_sweep lin3e98_train lin3e201_wake lin3e12_place lin3e17_val.
Lemma train_id p g r : 1<=p ->
 back1 p g r = trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^g *> r).
Proof.
 unfold back1. rewrite dts_dtsN. induction p;intro H;[lia|].
 destruct p;[reflexivity|]. rewrite dtr_S. cbn [dts trainR]. rewrite IHp by lia. reflexivity.
Qed.
Definition active q w V := length w=q /\ (Ew w=V)%Z.
Definition outval w G p := (64*absI (Ew w-Z.of_nat G) (dtsN p)+80)%Z.
Lemma raw_finish Y b : Y<>[] -> (b mod 4<=2)%N -> (1<=Ew Y-Z.of_N b)%Z ->
 exists W j, active (length Y+3) W (64*(Ew Y-Z.of_N b)+80)%Z /\
 forall l n rr, cfgR l n (regP [0] Y) (tc tE *> [S0]^^(N.to_nat b) *> Dd *> rr) -[tm]->*
 cfgK KV [0] W l (3*j+n) rr.
Proof.
 intros H M P.
 destruct (jumpS [0] ltac:(repeat constructor) tE (or_introl eq_refl) Y b H ltac:(lia))
  as (X & j & L & E & _ & _ & _ & J).
 set (d:=N.to_nat (b mod 4)).
 assert (D:(Ew X=Ew Y-Z.of_N b+Z.of_nat d)%Z) by (unfold d;lia).
 assert (A: d<3) by (unfold d;lia).
 assert (B: exists S, pureO ODd d=Some (S,true) /\ length S=3 /\
  (Eh [0%nat] (X++S)=64*(Ew Y-Z.of_N b)+80)%Z).
 { destruct d as [|[|[|d]]]; [| | |(clear - A;lia)]; eexists; (split;[reflexivity|]);(split;[reflexivity|]);
   rewrite Eh_app3;unfold Eh;cbn [edg hv];(clear - A D E;lia). }
 destruct B as (S & O & LS & V).
 exists (X++S),j. split.
 - split;[rewrite length_app,L,LS;reflexivity|]. unfold Eh in V. cbn [hv] in V. lia.
 - intros l n rr. pose proof (J l n (Dd *> rr)) as R. fold d in R.
   unfold regU in R. exact (eq_rect _ (fun c => _ -[tm]->* c) R _ (pure_end [0] X d ODd S true l (3*j+n) rr O)).
Qed.
Definition ok_train w G p :=
 w<>[] /\ 1<=p /\ G mod 4<=2 /\
 (4^Z.of_nat p+12*Z.of_nat (length w+p+3)<=Ew w-Z.of_nat G)%Z.
Theorem across_train w G p : ok_train w G p ->
 exists W j, active (length w+p+3) W (outval w G p) /\
 (12*Z.of_nat (length w+p+3)<=outval w G p)%Z /\
 forall l n g r, cfgR l n (regP [0] w) (tc tE *> [S0]^^G *> back1 p g r) -[tm]->*
 cfgK KV [0] W l (3*j+n) ([S0]^^g *> r).
Proof.
 intros (H & P & M & V).
 destruct (AnyE_dts2 p (Ew w-Z.of_N (N.of_nat G)) (N.of_nat G) (12*Z.of_nat (length w+p+3))
  ltac:(change (N.of_nat G mod N.of_nat 4<=2)%N;rewrite <- Nat2N.inj_mod;lia) ltac:(lia) ltac:(lia)) as (A & B & C).
 destruct (abs_anyC [0] ltac:(repeat constructor) (dtsN p) _ _ H A) as (Y & a & L & E & _ & R).
 rewrite dtsN_length in L.
 destruct (raw_finish Y _ ltac:(intro J;rewrite J in L;cbn [length] in L;lia) C ltac:(lia))
   as (W & b & [LW EW] & T).
 rewrite Nat2N.id in R. rewrite nat_N_Z in E,B.
 exists W,(b+a). split;[split;unfold outval;lia|]. split; [unfold outval;(clear - B L;lia)|].
 intros l n g r. rewrite train_id by lia.
 eapply evstep_trans;[apply R|].
 replace (3*(b+a)+n) with (3*b+(3*a+n)) by (clear;lia). apply T.
Qed.
End lin3e203_train.

Module lin3e203_ret.
Import lin3k_phi lin3d25_train lin3e17_any lin3e51_wake lin3e93_sweep lin3e136_gap lin3e203_train lin3e126_dv.
Definition power q := (4^Z.of_nat (q+3))%Z.
Lemma covers q W V g : 2<=q -> active q W V -> (power q<=Z.of_nat g)%Z ->
 12*q<=g /\ (0<=gdead q (V-Z.of_nat g))%Z.
Proof.
 intros H (L & E) A.
 pose proof (Ew_ub W) as B. rewrite L,E in B.
 pose proof (lin3k_phi.Lp_Z (q-1)) as K. replace (S (q-1)) with q in K by lia.
 assert (D:(1+3*Z.of_nat q<=4^Z.of_nat q)%Z).
 { clear. induction q;[cbn;lia|]. rewrite p4S,Nat2Z.inj_succ. lia. }
 unfold power in A. rewrite Nat2Z.inj_add,Z.pow_add_r in A by lia.
 change (4^Z.of_nat 3)%Z with 64%Z in A.
 unfold gdead. rewrite p4_eq. rewrite p4S in B |- *. lia.
Qed.
Definition remains q V g := Z.to_nat (gdead q (V-Z.of_nat g)).
Definition end_train q h r :=
 [S0]^^(6*Lp (q-1)) *> trainR (dts (q-1)) (Dv *> [S0]^^h *> r).
End lin3e203_ret.

Module lin3e136_dv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e82_word lin3c1_entry lin3e51_wake lin3e93_sweep lin3e107_cfold
 lin3s3_vdesc lin3s5_vdesc lin3e133_vlife lin3e126_dv lin3e136_gap.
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
      replace G' with (N.to_nat G - c - b) by (unfold G'; (clear - D E E3 ES HG Hq LC b p s;lia)). exact Run.
    + rewrite (cl_V [h] Z HH HZne) in Qn. cbn [hc] in Qn. clear - C D E3 EO ES Hq Qn s;lia.
    + rewrite (cl_V [h] Z HH HZne) in Qn. rewrite (cl_V [0] (W0 p) eq_refl Hne0). cbn [hc] in *. unfold G'. clear - C D E3 ES HB HL0 Hq Qn p s;lia.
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
  set (g := Z.to_nat (gdead q Iv)).
  replace (Z.to_nat (- (Iv + Z.of_nat h * p4 (S q) + bk q h))) with (DV p + g) by (unfold g; lia).
  eapply evstep_trans; [exact (Vdesc p Hp (ls l [2; X]) g r)|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l [2; X]) _ (walk_dstkV p Hp) sPO_WdV)|].
  unfold CHr. cbn [ls rs rc]. rewrite (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
End lin3e136_dv.

Module lin3e136_frz.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e82_word lin3e51_wakef lin3e93_sweep lin3e107_cfold lin3e52_even
 lin3e136_gap lin3e136_dv.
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
      by (fold F; unfold gfrz, cwx; fold wx; (clear - C2 D E E3 F HL Hneed T U UE wx;lia)).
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
      by (fold F; unfold gfrz, cwx; fold wx; (clear - C2 D E E3 Ex F HL Hneed U UE wx;lia)).
    exact (lin3c4_gap.ovf_pp_wipe' l K (3 * S rho + n') _ _).
  - lia.
Qed.
End lin3e136_frz.

Module lin3e136_ev.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e93_sweep
 lin3e107_cfold lin3e52_even lin3e126_dv lin3e136_gap lin3e136_dv lin3e136_frz.
Lemma after_step s obj len k Hd q F0 (g2 : nat) : StepOKC s obj len (k, Hd, q, F0) ->
  forall W G, Rep s W G -> forall l n r, exists W' G' n',
    Rep (k, Hd, q, (F0 - Z.of_nat g2)%Z) W' G' /\ g2 <= N.to_nat G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->* cfgK k Hd W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + cl k Hd W' + N.to_nat G' = n + clS s W + N.to_nat G + len + g2.
Proof.
  intros HS W G HR l n r. destruct (HS W G HR l n ([S0]^^g2 *> r)) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  exists W1, (G1 + N.of_nat g2)%N, n1. cbn [cfgS clS] in *.
  destruct HR1 as (A & B & C & D).
  split; [split; [exact A|]; split; [exact B|]; split; [exact C|]; lia|].
  split; [lia|]. split; [|lia].
  replace (N.to_nat (G1 + N.of_nat g2)) with (N.to_nat G1 + g2) by lia. rewrite zeros_add. exact R1.
Qed.
Section After.
Variables (s : sst) (obj : side -> side) (len : nat) (q : nat) (F0 : Z) (g2 : nat).
Hypothesis Hq : 2 <= q.
Hypothesis Hg2 : 12 * q <= g2.
Theorem death_E_after h : StepOKC s obj len (KE, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Db *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 3)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len KE [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (death_E h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|lia].
Qed.
Theorem death_1_after h : StepOKC s obj len (K1, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    ls l [2; X] {{C}}> [S1] *> [S0]^^(6 * Lp (q - 1) + 2) *>
      trainR (lin3e12_place.dtr (q - 1)) (mk6 *> [S0]^^6 *> lin3d27_death.Ddeath *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 4)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len K1 [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (lin3e136_d1.death_1 h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Theorem death_V_after h : StepOKC s obj len (KV, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (0 <= gdead q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->*
    ls l [2; X] {{C}}> [S1; S0] *> [S0] *> [S0]^^(6 * Lp (q - 1)) *> trainR (dts (q - 1)) (Dv *> [S0]^^(Z.to_nat (gdead q (F0 - Z.of_nat g2))) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q + 1)%Z.
Proof.
  intros HS HL Hg W G HR l n r.
  destruct (after_step s obj len KV [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (death_V h q _ W' G' Hq HR' ltac:(lia) ltac:(lia) Hg l n' r) as (X & R2 & EX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|lia].
Qed.
Theorem freeze_P_after k : k <> KV -> StepOKC s obj len (k, [], q, F0) ->
  (12 * Z.of_nat q <= F0)%Z -> (0 <= gfrz q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l K n r, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB (q - 1) (tc (kT k) *> [S0]^^(Z.to_nat (gfrz q (F0 - Z.of_nat g2))) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q - 4 - Z.of_nat (tlen (kT k)))%Z.
Proof.
  intros Hk HS HL Hg W G HR l K n r.
  destruct (after_step s obj len k [] q F0 g2 HS W G HR (ls l K) n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (freeze_P k q _ W' G' Hk Hq HR' ltac:(lia) ltac:(lia) Hg l K n' r) as (Zc & R2 & EX).
  exists Zc. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Theorem freeze_V_after : StepOKC s obj len (KV, [], q, F0) ->
  (12 * Z.of_nat q <= F0)%Z -> (0 <= gfrz q (F0 - Z.of_nat g2))%Z ->
  forall W G, Rep s W G -> forall l K n r, exists Zc,
    cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (lin3e52_even.fzV q ([S0]^^(Z.to_nat (gfrz q (F0 - Z.of_nat g2))) *> r)) /\
    (Z.of_nat Zc = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 - 4 * Z.of_nat q)%Z.
Proof.
  intros HS HL Hg W G HR l K n r.
  destruct (after_step s obj len KV [] q F0 g2 HS W G HR (ls l K) n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (freeze_V q _ W' G' ltac:(lia) HR' ltac:(lia) ltac:(lia) Hg l K n' r) as (Zc & R2 & EX).
  exists Zc. split; [eapply evstep_progress_trans; [exact R1|exact R2]|lia].
Qed.
Definition gback (h : nat) : nat := Z.to_nat (- (F0 - Z.of_nat g2 + Z.of_nat h * p4 (S q) + bk q h)).
Theorem backoff_after k h : k <> KV -> StepOKC s obj len (k, [h], q, F0) ->
  (12 * Z.of_nat q <= F0 + Z.of_nat h * p4 (S q))%Z -> (F0 - Z.of_nat g2 + Z.of_nat h * p4 (S q) + bk q h <= 0)%Z ->
  forall W G, Rep s W G -> forall l n r, exists X,
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj ([S0]^^g2 *> r)) -[tm]->* cfgK k [0] (W0 (q - 1)) (ls l [2; X]) 2 ([S0]^^(gback h) *> r) /\
    (Z.of_nat X = Z.of_nat (n + clS s W + N.to_nat G + len) + F0 + p4 (S q) - 4 * Z.of_nat q - 3 - Z.of_nat (tlen (kT k)))%Z /\
    (X + 4) + 2 + cl k [0] (W0 (q - 1)) + gback h = n + clS s W + N.to_nat G + len + g2.
Proof.
  intros Hk HS HL HB W G HR l n r.
  destruct (after_step s obj len k [h] q F0 g2 HS W G HR l n r) as (W' & G' & n' & HR' & HG' & R1 & Q1).
  destruct (backoff k h q _ W' G' Hk Hq HR' ltac:(lia) ltac:(lia) HB) as (_ & F).
  destruct (F l n' r) as (X & R2 & EX & QX).
  exists X. split; [eapply evstep_trans; [exact R1|exact R2]|]. split; [lia|]. unfold gback. lia.
Qed.
End After.
End lin3e136_ev.

Module lin3e197_turn.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e17_any lin3b1_jump lin3e26_step lin3e82_word lin3e107_cfold lin3e136_gap
 lin3e15_psi lin3e136_ev lin3c3_marker lin3t_lang lin3s7_blk lin3e93_sweep.
Definition W1 p := blk p (Lp p - 1).
Lemma high p : 1 <= p -> length (W1 p) = p /\
  phiO p (Lp p) = (2 :: [1]) ++ dg (W1 p) ++ [0] /\
  (Ew (W1 p) + Z.of_N (cellsW (W1 p)) = p4 (S p) - 2 * Z.of_nat p - 4)%Z.
Proof.
  intro Hp. pose proof (Lp_pos p). unfold W1.
  assert (HN : (N.of_nat (Lp p - 1) < LpN p)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk p (Lp p - 1))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  split; [apply blk_len|]. split.
  - unfold phiO. rewrite Nat.leb_refl. destruct (Lp p =? 0) eqn:D; [apply Nat.eqb_eq in D; lia|reflexivity].
  - destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E.
    rewrite Ew_Ev, blk_len in E. rewrite <- blkN_eq in E at 1. rewrite idx_blkN in E by exact HN.
    rewrite p4_Lp. lia.
Qed.
Definition upcost p := usedF (FO p tE) (2*Lp p-2) (Lp p-2).
Definition launch p l G r := cfgR l 2 (enc (phiO p (2*Lp p-2))) ([S0]^^G *> r).
Definition surplus p G :=
  (2*p4 (S p) - 2*Z.of_nat p - 10 - Z.of_N (cellsW (W0 p)) - Z.of_nat G)%Z.
Lemma lift_cost p : 1<=p ->
  (Z.of_nat (upcost p) = 3*Z.of_nat (Lp p) - 5
    + Z.of_N (cellsW (W1 p)) - Z.of_N (cellsW (W0 p)))%Z.
Proof.
  intro P. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  destruct (W0_facts p P) as (_ & L & _ & X & _).
  destruct (high p P) as (M & Y & _).
  pose proof (usedF_eq (FO p tE) (2*Lp p-2) (Lp p-2) (or_introl eq_refl)
    ltac:(cbn [maxS]; lia) ltac:(lia)) as U. fold (upcost p) in U.
  replace (2*Lp p-2-(Lp p-2)) with (Lp p) in U by lia.
  unfold cellsF, encF in U. cbn [phiF fst snd] in U. rewrite X,Y in U.
  change (enc ((2 :: [0]) ++ dg (W0 p) ++ [0])) with (regP [0] (W0 p)) in U.
  change (enc ((2 :: [1]) ++ dg (W1 p) ++ [0])) with (regP [1] (W1 p)) in U.
  rewrite !rl_regP, L,M in U by reflexivity. cbn [hc] in U. lia.
Qed.
Lemma cross p G : 1<=p -> 4*Lp p <= G ->
  Rep (KE,[1],p,(surplus p G - p4 (S p))%Z) (W1 p) (N.of_nat (G-upcost p)) /\
  forall l r, launch p l G r -[tm]->+
   cfgK KE [1] (W1 p) l (3*(Lp p-2)+2) ([S0]^^(G-upcost p) *> r).
Proof.
  intros P B. pose proof (lin3c1_entry.Lp_ge5 p P) as A.
  pose proof (usedF_le4 (FO p tE) (2*Lp p-2) (or_introl eq_refl) ltac:(cbn [maxS];lia)
    (Lp p-2) ltac:(lia)) as T. fold (upcost p) in T.
  destruct (high p P) as (L & Y & E).
  split.
  - split; [intro J; rewrite J in L; cbn in L; lia|]. split; [exact L|]. split; [reflexivity|].
    unfold Eh. rewrite L, <- p4_eq. cbn [hv]. unfold surplus.
    pose proof (lift_cost p P). rewrite p4_Lp in *. lia.
  - intros l r.
    destruct (phi_jump (FO p tE) (2*Lp p-2) (Lp p-2) (G-upcost p) l 2 r
      (or_introl eq_refl) ltac:(cbn [maxS]; lia) ltac:(lia)) as (t & H & R).
    fold (upcost p) in R.
    replace (upcost p+(G-upcost p)) with G in R by lia.
    replace (2*Lp p-2-(Lp p-2)) with (Lp p) in R by lia.
    cbn [phiF fst snd] in R. rewrite Y in R.
    destruct t; [lia|eapply multistep_progress; exact R].
Qed.
Definition gap1 p := 6 * Lp (p-1).
Definition shrink p G := Z.to_nat
  (Z.of_nat (gap1 p) - 4*surplus p G - 4 - bk (S p) 1).
Lemma base_scale p : p4 (S (S p)) = (4 * p4 (S p))%Z.
Proof. rewrite !p4_eq, p4S. reflexivity. Qed.
Lemma small_bk p : 1<=p -> (bk (S p) 1 + Ew (W0 p) = p4 (S p))%Z.
Proof.
  intro P. destruct (W0_facts p P) as (_ & _ & _ & _ & _ & E).
  unfold bk,offh. replace (S p - 1) with p by lia. cbn [Nat.eqb]. lia.
Qed.
Definition permit p G :=
  2<=p /\ 4*Lp p <= G /\
  (16*Z.of_nat p + 24 <= surplus p G /\
   4*surplus p G + 4 + bk (S p) 1 <= Z.of_nat (gap1 p))%Z.
Theorem one_descent p G : permit p G -> forall l r, exists X,
  launch p l G (mk6 *> [S0]^^(gap1 p) *> r) -[tm]->+
  launch p (ls l [2;X]) (shrink p G) r /\
  X + 6 + cl KE [0] (W0 p) + shrink p G =
  3*(Lp p-2)+2 + cl KE [1] (W1 p) + (G-upcost p) + 6 + gap1 p.
Proof.
  intros (P & B & L & U) l r.
  destruct (cross p G ltac:(lia) B) as (HR & R).
  set (a := 16*p+24). set (b := gap1 p - a).
  assert (H : 12*S p <= b /\ a + b = gap1 p).
  { unfold b,a. pose proof (small_bk p ltac:(lia)) as K.
    destruct (W0_facts p ltac:(lia)) as (_&_&_&_&_&E). lia. }
  set (I := (surplus p G - p4 (S p))%Z).
  set (F := (4*I+4-Z.of_nat a)%Z).
  set (s := (KE,[1],p,I)).
  assert (M : vmk s (N.of_nat a) = Some (KE,[1],S p,F)).
  { unfold vmk,s. cbv zeta. unfold F. rewrite nat_N_Z.
    assert (J : (16*Z.of_nat p+24 <= lval [1%nat] p I)%Z).
    { unfold lval,I. cbn [hv]. lia. }
    destruct (bres I) as [|[|[|[|j]]]]; repeat rewrite Z.leb_le;
      repeat match goal with |- context [Z.leb ?x ?y] =>
        rewrite (proj2 (Z.leb_le x y) ltac:(unfold a; (clear - I J P;lia))) end; reflexivity. }
  pose proof (StepOKC_mk _ _ _ M) as Y. rewrite Nat2N.id in Y.
  pose proof (base_scale p) as Sc.
  destruct (backoff_after s _ _ (S p) F b ltac:(lia) (proj1 H) KE 1 ltac:(discriminate) Y
    ltac:(unfold F,I; lia) ltac:(unfold F,I; lia)
    _ _ HR l (3*(Lp p-2)+2) r) as (X & T & _ & C).
  assert (E : gback (S p) F b 1 = shrink p G).
  { unfold gback,shrink,F,I. f_equal. clear - H P Sc a b;lia. }
  rewrite Nat2N.id, E in T,C.
  replace (S p-1) with p in T,C by lia.
  exists X. split; [|unfold s in C; cbn [clS] in C; lia].
  eapply progress_evstep_trans; [apply R|].
  unfold launch. rewrite (proj1 (proj2 (proj2 (proj2 (W0_facts p ltac:(clear - P;lia)))))).
  rewrite <- (proj2 H), (zeros_split a b). exact T.
Qed.
End lin3e197_turn.

Module lin3e201_absorb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e90_dig lin3e107_frzv lin3e126_frz2 lin3e201_wake.
Section Frz2.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma wake_touch1 D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> back1 p' g r).
Proof. intro HS. apply (touch_walk _ _ _ _ _ _ HS). rewrite stkL_stk. exact (stack1 p' Y N g (1 :: rev K3) l (3 + n) r Hp EY HN ltac:(discriminate)). Qed.
Theorem absorb1 h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * (Eh [h] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> fzV Y ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> back1 p' g r).
Proof.
 exact (frozen_t1_law_hdN 1 (le_n 1) (6 * Lp p') Y (fun r => [S1] *> [S0]^^(N + g) *> r) (fun r => back1 p' g r) (wake_touch1) h X).
Qed.
End Frz2.
End lin3e201_absorb.

Module lin3e608_balance.
Import Individual62 lin3e105_tw lin3e107_cfold lin3e136_dv lin3e82_word lin3e15_psi lin3e17_any lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cancel_head h W P :
 okG W -> length W=P -> (h<=1)%nat -> (2<=P)%nat ->
 4+3*Z.of_N (sOf h P W)-Z.of_nat (cl KV [h] W)-Eh [h] W =
 p4 (S P)-4*Z.of_nat P-1.
Proof.
 intros A L H B. destruct (okG_blk W A) as (F & _).
 pose proof (idx3 W F) as X. rewrite Ew_Ev,L in X.
 pose proof (LpN3 P). rewrite cl_V by
  (try (cbn [hok];apply Nat.leb_le;lia);intro J;rewrite J in L;cbn in L;lia).
 change (hc [h]) with (3+h)%nat.
 unfold Eh,sOf,hv. rewrite p4_eq,L.
 destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb];lia.
Qed.
End lin3e608_balance.
