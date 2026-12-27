From L3 Require Import c0_to_c0_closure d40_to_r20_jumpc e12_to_e17_bval e48_to_e88_norm e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3k_phi lin3b1_jump lin3e15_psi lin3e82_word.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s7_cells lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_norm lin3e88_dec
 lin3e88_pure lin3e88_law lin3e90_inv lin3e90_run lin3e90_endd.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cyo (w : list ps) : bool := snd (fst (rnd w)).
Definition hdc (c : bool) (Hd : list nat) : list nat := if c then [1] else Hd.
Lemma inOK_len v T (w w' : list ps) : inOK v T w -> w <> [] -> length w' = length w -> inOK v T w'.
Proof. destruct v; cbn [inOK]; intros H Hne L; [exact (ne_len' w w' Hne L)|exact H]. Qed.
Lemma round_hd v T Hd w l n r : hok Hd = true -> inOK v T w -> w <> [] -> (cyo w = true -> Hd = [0]) ->
  cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(if snd (rnd w) then 4 else 0) *> r) -[tm]->+
  cfgR l (3 + n) (rin v (hdc (cyo w) Hd) (rw w)) (tc (tin v T (rw w)) *> r).
Proof.
  intros HH HI Hne HC. unfold cyo, rw in *. destruct (rnd w) as [[w1 c1] e] eqn:E. cbn [fst snd] in *.
  destruct (rnd_law w w1 c1 e E) as (L & EE & _).
  assert (Hne1 : w1 <> []) by exact (ne_len' w w1 Hne L).
  assert (HH1 : hok (hdc c1 Hd) = true) by (destruct c1; [reflexivity|exact HH]).
  destruct v; cbn [rin tin inOK] in *.
  - destruct (snoc_ex w Hne) as (u & x & EW).
    destruct (bridgeV Hd u x (hok_le Hd HH)) as [cells HB]. rewrite <- EW, E in HB.
    assert (EB : enc (vbodyc c1 Hd w1) = regV (hdc c1 Hd) w1).
    { destruct c1; [rewrite (HC eq_refl)|]; reflexivity. }
    rewrite EB in HB. change (enc (vbody Hd w)) with (regV Hd w) in HB.
    pose proof (Wt_round _ _ _ _ _ HB) as HW.
    pose proof (Wt_regV Hd w HH Hne) as W0. pose proof (Wt_regV (hdc c1 Hd) w1 HH1 Hne1) as W1.
    assert (EC : Z.of_nat cells = (4 * b2z e)%Z).
    { destruct c1; cbn [hdc] in *.
      - rewrite (HC eq_refl) in *. unfold Eh, hv, cV in W0, W1. rewrite L in W1. cbn [b2z] in EE. lia.
      - unfold Eh in W0, W1. rewrite L in W1. cbn [b2z] in EE. lia. }
    replace (if e then 4 else 0) with cells by (destruct e; cbn [b2z] in EC; lia).
    exact (roundT_sound _ _ _ _ _ l n r HB).
  - pose proof (bridge Hd w T (hok_le Hd HH) HI) as HB. rewrite E in HB.
    assert (EB : enc (addLast c1 (2 :: Hd) ++ dg w1 ++ [0]) = regP (hdc c1 Hd) w1).
    { destruct c1; [rewrite (HC eq_refl)|]; reflexivity. }
    rewrite EB in HB. exact (roundT_sound _ _ _ _ _ l n r HB).
Qed.
Lemma runs_nc v T Hd : hok Hd = true -> forall i w, inOK v T w -> w <> [] -> (forall j, j < i -> cyo (itw j w) = false) ->
  exists ck, ck <= 4 * i /\ (Z.of_nat ck = Ew w - Ew (itw i w))%Z /\ forall l n r,
    cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^ck *> r) -[tm]->* cfgR l (3 * i + n) (rin v Hd (itw i w)) (tc (tin v T (itw i w)) *> r).
Proof.
  intros HH. induction i as [|i IH]; intros w HI Hne HC.
  - exists 0. split; [lia|]. split; [cbn [itw]; lia|]. intros l n r. apply evstep_refl.
  - pose proof (HC 0 ltac:(lia)) as H0. cbn [itw] in H0.
    pose proof (fun l n r => round_hd v T Hd w l n r HH HI Hne ltac:(rewrite H0; discriminate)) as R0. rewrite H0 in R0. cbn [hdc] in R0.
    assert (L : length (rw w) = length w) by apply rw_length.
    destruct (IH (rw w) (inOK_len v T w _ HI Hne L) (ne_len' w _ Hne L)) as (ck & Hck & Eck & R).
    { intros j Hj. exact (HC (S j) ltac:(lia)). }
    assert (EE : (Ew (rw w) = Ew w - 4 * b2z (snd (rnd w)))%Z).
    { unfold rw, cyo in *. destruct (rnd w) as [[w1 c1] e] eqn:E. cbn [fst snd] in *. subst c1.
      destruct (rnd_law w w1 false e E) as (_ & EE & _). cbn [b2z] in EE. lia. }
    exists ((if snd (rnd w) then 4 else 0) + ck). split; [destruct (snd (rnd w)); lia|].
    split; [cbn [itw]; destruct (snd (rnd w)); cbn [b2z] in EE; lia|].
    intros l n r. rewrite zsplit. eapply evstep_trans; [apply progress_evstep; apply R0|].
    cbn [itw]. replace (3 * S i + n) with (3 * i + (3 + n)) by lia. apply R.
Qed.
Lemma end_round : forall f w, N.to_nat (nfrz w) <= f -> w <> [] -> (0 <= Ew w)%Z ->
  exists k, (Ew (itw (S k) w) = Ew w - 4)%Z /\ forall j, j < S k -> cyo (itw j w) = false.
Proof.
  induction f as [|f IH]; intros w Hf Hne HE; destruct (rnd w) as [[w1 c1] e] eqn:E;
    pose proof (no_carry w w1 c1 e Hne HE E) as Hc; subst c1;
    destruct (rnd_law w w1 false e E) as (L & EE & [(-> & _)|(-> & HF & _)]); cbn [b2z b2n] in *.
  - exists 0. split; [cbn [itw]; unfold rw; rewrite E; cbn [fst]; lia|]. intros j Hj. assert (j = 0) by lia. subst j.
    cbn [itw]. unfold cyo. rewrite E. reflexivity.
  - lia.
  - exists 0. split; [cbn [itw]; unfold rw; rewrite E; cbn [fst]; lia|]. intros j Hj. assert (j = 0) by lia. subst j.
    cbn [itw]. unfold cyo. rewrite E. reflexivity.
  - destruct (IH w1 ltac:(lia) (ne_len' w w1 Hne L) ltac:(lia)) as (k & Ek & Hk).
    assert (ER : rw w = w1) by (unfold rw; rewrite E; reflexivity).
    exists (S k). split; [cbn [itw] in *; rewrite ER; lia|].
    intros [|j] Hj; [cbn [itw]; unfold cyo; rewrite E; reflexivity|]. cbn [itw]. rewrite ER. apply Hk. lia.
Qed.
Lemma nc_path : forall m w, w <> [] -> (4 * Z.of_nat m <= Ew w)%Z ->
  exists k, (Ew (itw k w) = Ew w - 4 * Z.of_nat m)%Z /\ forall j, j < k -> cyo (itw j w) = false.
Proof.
  induction m as [|m IH]; intros w Hne HE.
  - exists 0. split; [cbn [itw]; lia|]. intros j Hj. lia.
  - destruct (end_round _ w (le_n _) Hne ltac:(lia)) as (k1 & E1 & H1).
    destruct (IH (itw (S k1) w) (ne_len' w _ Hne (itw_length _ _)) ltac:(lia)) as (k2 & E2 & H2).
    exists (S k1 + k2). split; [rewrite itw_add; lia|].
    intros j Hj. destruct (Nat.lt_ge_cases j (S k1)) as [Hl|Hg]; [exact (H1 j Hl)|].
    replace j with (S k1 + (j - S k1)) by lia. rewrite itw_add. apply H2. lia.
Qed.
Theorem jump_any v T Hd m w : hok Hd = true -> inOK v T w -> w <> [] -> (4 * Z.of_nat m <= Ew w)%Z ->
  exists k, (Ew (itw k w) = Ew w - 4 * Z.of_nat m)%Z /\ length (itw k w) = length w /\ (okG w -> okG (itw k w)) /\ forall l n r,
    cfgR l n (rin v Hd w) (tc (tin v T w) *> [S0]^^(4 * m) *> r) -[tm]->* cfgR l (3 * k + n) (rin v Hd (itw k w)) (tc (tin v T (itw k w)) *> r).
Proof.
  intros HH HI Hne HE. destruct (nc_path m w Hne HE) as (k & Ek & Hk).
  destruct (runs_nc v T Hd HH k w HI Hne Hk) as (ck & _ & Eck & R).
  exists k. split; [exact Ek|]. split; [apply itw_length|]. split; [apply okG_itw|].
  replace (4 * m) with ck by lia. exact R.
Qed.
Definition stopP (w : list ps) : bool := (okGb w && (0 <=? Ew w)%Z) || cyo w.
Lemma first_stop : forall n w, (forall j, j <= n -> stopP (itw j w) = false) \/
  (exists i, i <= n /\ stopP (itw i w) = true /\ forall j, j < i -> stopP (itw j w) = false).
Proof.
  induction n as [|n IH]; intro w; destruct (stopP w) eqn:E0.
  - right. exists 0. split; [lia|]. split; [exact E0|]. intros j Hj. lia.
  - left. intros j Hj. assert (j = 0) by lia. subst j. exact E0.
  - right. exists 0. split; [lia|]. split; [exact E0|]. intros j Hj. lia.
  - destruct (IH (rw w)) as [H|(i & Hi & HS & HB)].
    + left. intros [|j] Hj; [exact E0|]. cbn [itw]. apply H. lia.
    + right. exists (S i). split; [lia|]. split; [exact HS|]. intros [|j] Hj; [exact E0|]. cbn [itw]. apply HB. lia.
Qed.
Lemma idx_dec : forall k v, okG v -> (forall j, j < k -> cyo (itw j v) = false) -> (idx (itw k v) + N.of_nat k = idx v)%N.
Proof.
  induction k as [|k IH]; intros v Hv HC; [cbn [itw]; lia|].
  pose proof (HC 0 ltac:(lia)) as H0. cbn [itw] in H0. unfold cyo in H0.
  destruct (rnd_okG v Hv) as [e E]. rewrite E in H0. cbn [fst snd] in H0. apply N.eqb_neq in H0.
  destruct (okG_blk v Hv) as (_ & Hlt & _).
  assert (ER : rw v = blkN (length v) (idx v - 1)).
  { unfold rw. rewrite E. cbn [fst]. destruct (N.eqb_spec (idx v) 0); [congruence|reflexivity]. }
  assert (EI : idx (rw v) = (idx v - 1)%N) by (rewrite ER; apply idx_blkN; lia).
  specialize (IH (rw v) (okG_rw v Hv) ltac:(intros j Hj; exact (HC (S j) ltac:(lia)))).
  cbn [itw]. lia.
Qed.
Lemma stop_exists W : W <> [] ->
  exists i, i <= 5 * length W + 1 /\ stopP (itw i W) = true /\ forall j, j < i -> stopP (itw j W) = false.
Proof.
  intro Hne. destruct (first_stop (5 * length W + 1) W) as [H|H]; [exfalso|exact H].
  set (q := length W) in *. set (v := itw (3 * q) W).
  assert (Hv : okG v) by (apply reach_ge; unfold q; lia).
  assert (HC : forall j, j < 2 * q + 1 -> cyo (itw j v) = false).
  { intros j Hj. unfold v. rewrite <- itw_add. pose proof (H (3 * q + j) ltac:(lia)) as HS. unfold stopP in HS.
    apply orb_false_elim in HS. exact (proj2 HS). }
  pose proof (idx_dec (2 * q + 1) v Hv HC) as HI.
  pose proof (H (3 * q) ltac:(lia)) as HS. fold v in HS. unfold stopP in HS. apply orb_false_elim in HS. destruct HS as [HS _].
  rewrite (proj2 (okGb_ok v) Hv) in HS. cbn [andb] in HS. apply Z.leb_gt in HS.
  destruct (okG_blk v Hv) as (Hf & _ & _). pose proof (idx3 v Hf) as E3. rewrite Ew_Ev in E3.
  pose proof (cellsW_le v) as HCl. assert (LV : length v = q) by (unfold v; apply itw_length). rewrite LV in *. lia.
Qed.
Theorem norm_hd0 v T W : inOK v T W -> W <> [] -> (32 * Z.of_nat (length W) + 8 <= Ew W + 4 ^ Z.of_nat (S (length W)))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length W /\
    (Ew Z = Ew W + Z.of_nat h * 4 ^ Z.of_nat (S (length W)) - Z.of_nat c)%Z /\ c <= 32 * length W + 8 /\
    forall l n r, cfgR l n (rin v [0] W) (tc (tin v T W) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (rin v [h] Z) (tc (tin v T Z) *> r).
Proof.
  intros HI Hne HE. destruct (stop_exists W Hne) as (i & Hi & HS & HB).
  assert (HC : forall j, j < i -> cyo (itw j W) = false).
  { intros j Hj. pose proof (HB j Hj) as H. unfold stopP in H. apply orb_false_elim in H. exact (proj2 H). }
  destruct (runs_nc v T [0] eq_refl i W HI Hne HC) as (ck & Hck & Eck & R1).
  set (V := itw i W) in *. assert (LV : length V = length W) by apply itw_length.
  assert (HVne : V <> []) by exact (ne_len' W V Hne LV).
  assert (HIV : inOK v T V) by exact (inOK_len v T W V HI Hne LV).
  unfold stopP in HS. apply orb_true_elim in HS. destruct HS as [HS|HS].
  - apply andb_true_iff in HS. destruct HS as [HS1 HS2]. apply okGb_ok in HS1. apply Z.leb_le in HS2.
    exists 0, V, i, ck. split; [lia|]. split; [exact HS1|]. split; [apply idx_pos; assumption|]. split; [exact LV|].
    split; [lia|]. split; [lia|exact R1].
  - pose proof (fun l n r => round_hd v T [0] V l n r eq_refl HIV HVne (fun _ => eq_refl)) as R2. rewrite HS in R2. cbn [hdc] in R2.
    assert (EE : (Ew (rw V) = Ew V - 4 * b2z (snd (rnd V)) + 4 ^ Z.of_nat (S (length W)))%Z).
    { unfold rw, cyo in *. destruct (rnd V) as [[w1 c1] e] eqn:E. cbn [fst snd] in *. subst c1.
      destruct (rnd_law V w1 true e E) as (_ & EE & _). cbn [b2z] in EE. rewrite LV in EE. lia. }
    assert (L1 : length (rw V) = length W) by (rewrite rw_length; exact LV).
    assert (Hne1 : rw V <> []) by exact (ne_len' W _ Hne L1).
    assert (HI1 : inOK v T (rw V)) by exact (inOK_len v T W _ HI Hne L1).
    set (e4 := if snd (rnd V) then 4 else 0) in *.
    assert (He4 : Z.of_nat e4 = (4 * b2z (snd (rnd V)))%Z) by (unfold e4; destruct (snd (rnd V)); reflexivity).
    assert (HE1 : (12 * Z.of_nat (length (rw V)) <= Ew (rw V))%Z) by (rewrite L1; destruct (snd (rnd V)); cbn [b2z] in *; lia).
    destruct (norm_run v T [1] (rw V) (const s0) 0 (const s0) eq_refl HI1 Hne1 HE1) as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _).
    set (k := tnorm (3 * length (rw V)) (rw V)) in *. set (Z := itw k (rw V)) in *.
    exists 1, Z, (k + 1 + i), (ck + (e4 + ckW (rw V) Z)). split; [lia|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
    split; [lia|]. split; [unfold e4; destruct (snd (rnd V)); lia|].
    intros l n r. rewrite !zsplit. eapply evstep_trans; [apply R1|].
    eapply evstep_trans; [apply progress_evstep; apply R2|].
    destruct (norm_run v T [1] (rw V) l (3 + (3 * i + n)) r eq_refl HI1 Hne1 HE1) as (R3 & _).
    fold k in R3. fold Z in R3. replace (3 * (k + 1 + i) + n) with (3 * k + (3 + (3 * i + n))) by lia. exact R3.
Qed.
Theorem tailnorm v T h W : h <= 1 -> inOK v T W -> W <> [] ->
  (32 * Z.of_nat (length W) + 8 <= Ew W + 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h))%Z ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length W /\
    (Ew Z + 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h') = Ew W + 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h) - Z.of_nat c)%Z /\
    c <= 32 * length W + 8 /\
    forall l n r, cfgR l n (rin v [h] W) (tc (tin v T W) *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (rin v [h'] Z) (tc (tin v T Z) *> r).
Proof.
  intros Hh HI Hne HE. h01 h.
  - destruct (norm_hd0 v T W HI Hne ltac:(lia)) as (h' & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & R).
    exists h', Z, k, c. repeat split; try assumption; lia.
  - assert (HE1 : (12 * Z.of_nat (length W) <= Ew W)%Z) by lia.
    destruct (norm_run v T [1] W (const s0) 0 (const s0) eq_refl HI Hne HE1) as (_ & A1 & A2 & A3 & A4 & A5 & A6 & _).
    set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *.
    exists 1, Z, k, (ckW W Z). split; [lia|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [lia|]. split; [lia|].
    intros l n r. destruct (norm_run v T [1] W l n r eq_refl HI Hne HE1) as (R & _). exact R.
Qed.
Lemma fs_hd h W : h <= 1 -> (2 * fs ([h] ++ dg W ++ [0])%nat = 4 ^ Z.of_nat (S (length W)) * (1 - Z.of_nat h) + Ew W)%Z.
Proof.
  intro Hh. unfold fs, fin. cbn [app stD]. unfold step. cbn [fst snd].
  destruct (stD_dg W (Z.of_nat h + 2 * 0) (1 - Z.of_nat h + 2 * 0)) as [A A']. rewrite stD_app.
  destruct (stD (Z.of_nat h + 2 * 0, 1 - Z.of_nat h + 2 * 0)%Z (dg W)) as [s' t']. cbn [stD fst snd] in *. unfold step. cbn [fst snd].
  rewrite p4S. h01 h; lia.
Qed.
Theorem finish2c T Dn m q : T = tE \/ T = t1 -> Inv Dn -> potD 1 Dn <= m -> length Dn = 2 * q + 2 -> 1 <= q ->
  (4 * (Z.of_nat m + 1) + 32 * Z.of_nat q + 8 <= 2 * fs Dn)%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = q /\
    (Ew Z = 2 * fs Dn - Z.of_nat c - 4 * 4 ^ Z.of_nat q * (1 - Z.of_nat h))%Z /\ c <= 4 * (m + 1) + 32 * q + 8 /\
    forall l n r, cfgR l n (enc (2 :: Dn)) (tc T *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc T *> r).
Proof.
  intros HT HI Hm HL Hq HF.
  destruct (gnorm T [] HT ltac:(constructor) m Dn Hm HI ltac:(lia)) as (k1 & c1 & D' & Hk & Hc & P1 & P2 & P3 & P4 & R).
  destruct (PF_form D' P1) as (Hd2 & W & -> & L1 & L2).
  destruct Hd2 as [|h [|h2 Hd2]]; cbn [length] in *; [lia| |lia]. assert (LW : length W = q) by lia.
  assert (Hh : h <= 1). { unfold Inv in P2. cbn [app AD] in P2. destruct P2 as [P2 _]. cbn [fst] in P2. pose proof (hf_spec h). destruct h as [|[|h]]; try lia. }
  assert (HWne : W <> []) by (intro E; subst W; cbn in LW; lia).
  pose proof (fs_hd h W Hh) as A.
  destruct (tailnorm false T h W Hh HT HWne ltac:(lia)) as (h' & Z & k & c & B0 & B1 & B2 & B3 & B4 & B5 & R2).
  rewrite LW, p4S in *.
  exists h', Z, (k1 + k), (c1 + c). split; [exact B0|]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
  split; [lia|]. split; [lia|].
  intros l n r. rewrite zsplit. eapply evstep_trans; [apply progress_evstep; apply R|].
  replace (3 * (k1 + k) + n) with (3 * k + (3 * k1 + n)) by lia. exact (R2 l (3 * k1 + n) r).
Qed.
