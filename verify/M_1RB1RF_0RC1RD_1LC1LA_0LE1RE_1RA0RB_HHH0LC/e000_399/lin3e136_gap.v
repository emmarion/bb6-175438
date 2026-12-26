From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e9_unit.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3s7_blk lin3e15_psi lin3e17_any lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3c1_entry lin3e51_blife lin3e51_wake lin3e93_sweep lin3e107_cons lin3e107_cfold lin3s3_fdesc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  pose proof (Lp_ge5 (q - 1) ltac:(lia)) as H5.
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
  assert (Eb : (Z.of_nat b = Ew Z + bk q h)%Z) by (unfold bk; lia).
  split.
  - split; [exact Hne0|]. split; [exact HL0|]. split; [reflexivity|].
    assert (EP4 : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
    unfold Eh. cbn [hv]. rewrite HL0. unfold G', bk. lia.
  - intros l n r. destruct (R l n r) as (n' & Rn & Qn).
    destruct (fstep q T s n' (N.to_nat G - c) l r _ _ c1 HT Hq Hs Hc1 ltac:(fold b; lia)) as (_ & _ & Run). fold b in Run.
    exists (6 + 3 * s + n'). split; [|split].
    + eapply evstep_trans; [exact Rn|]. rewrite !cfgK_P by exact Hk. fold T. rewrite <- EPs, <- EP0'.
      replace G' with (N.to_nat G - c - b) by (unfold G'; lia). exact Run.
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
  unfold gdead, bk in *. split; lia.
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
