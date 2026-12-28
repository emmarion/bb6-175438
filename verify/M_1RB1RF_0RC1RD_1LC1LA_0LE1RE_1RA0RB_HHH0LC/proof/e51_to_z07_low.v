(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb e0_to_e0_fastphi
 e15_to_e17_bval e17_to_e54_endl e22_aend_to_aend e22_to_e57_ev e35_to_e702_origin e50_to_e54_e3end e54_to_e90_res e9_to_e16_pi m3_to_s6_dd r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e98_train.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e49_te lin3e50_btrain lin3s7_blk lin3s7_cells lin3e15_psi
 lin3e17_word lin3e17_val lin3e17_any lin3e48_abse lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e51_wake lin3e51_wakef
 lin3e51_vseg.
Local Open Scope Z_scope.
Lemma Ew_mod4 w : exists m, Ew w = 4 * m.
Proof.
  induction w as [|x v [m IH]]; [exists 0; reflexivity|]. cbn [Ew]. rewrite p4S, IH.
  exists (edg x * 4 ^ Z.of_nat (length v) + m). ring.
Qed.
Lemma Ew_pb X b : (b <= 2)%N -> Ew (X ++ [pb b]) = 4 * Ew X + 4 - 4 * Z.of_N b.
Proof.
  intro H. rewrite Ew_app. cbn [length]. change (4 ^ Z.of_nat 1) with 4.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia.
Qed.
Lemma Ew_pbD X b : (b <= 2)%N -> Ew (X ++ [pb b; pD]) = 16 * Ew X + 16 - 16 * Z.of_N b.
Proof.
  intro H. rewrite Ew_app. cbn [length]. change (4 ^ Z.of_nat 2) with 16.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia.
Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Definition went T w w' j g := length w' = length w /\ Ew w' = Ew w - g /\ ~ In pBp w' /\ (okG w -> okG w') /\
  (N.of_nat (3 * j) + cellsW w' = cellsW w + Z.to_N g)%N /\
  forall l n r, cfgR l n (regU U w) (tc T *> [S0]^^(Z.to_nat g) *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Lemma okG_step w w1 c e : rnd w = (w1,c,e) -> okG w -> okG w1.
Proof. intros E H. replace w1 with (rw w) by (unfold rw; rewrite E; reflexivity). exact (okG_rw _ H). Qed.
Lemma wnormS T (HT : T = tE \/ T = t1) : forall m w, (N.to_nat (nfrz w) <= m)%nat -> w <> [] -> 0 <= Ew w -> exists w' j, went T w w' j 0.
Proof.
  induction m as [|m IH]; intros w Hm Hne H0; destruct (rnd w) as [[w1 c] e] eqn:E;
    destruct (rnd_law w w1 c e E) as (L & EE & [(-> & Hb & EC) | (-> & EF & EC)]);
    try (exists w, 0%nat; repeat split; [lia|exact Hb|tauto|cbn;lia|intros; apply evstep_refl]).
  - lia.
  - assert (Ec := no_carry w w1 c false Hne H0 E). subst c. cbn [b2z b2n] in *.
    destruct (IH w1 ltac:(lia) (ne_len w w1 Hne L) ltac:(lia)) as (w' & j & L' & E' & Hb' & HK' & Q' & R').
    exists w', (S j). split; [lia|]. split; [lia|]. split; [exact Hb'|]. split; [intro Hok; exact (HK' (okG_step _ _ _ _ E Hok))|]. split; [lia|]. intros l n r.
    pose proof (wround U w T l n r HU HT w1 false false E) as R. cbn [addLast] in R.
    eapply evstep_trans; [apply progress_evstep; exact R|]. replace (3 * S j + n)%nat with (3 * j + (3 + n))%nat by lia. apply R'.
Qed.
Lemma wjumpS T (HT : T = tE \/ T = t1) : forall k w, w <> [] -> 0 <= Ew w - 4 * Z.of_nat k -> exists w' j, went T w w' j (4 * Z.of_nat k).
Proof.
  induction k as [|k IH]; intros w Hne H0; destruct (wnormS T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w0 & j0 & L0 & E0 & Hb0 & HK0 & Q0 & R0).
  - exists w0, j0. exact (conj L0 (conj E0 (conj Hb0 (conj HK0 (conj Q0 R0))))).
  - assert (Hne0 := ne_len w w0 Hne L0). destruct (rnd w0) as [[w1 c] e] eqn:E.
    destruct (rnd_law w0 w1 c e E) as (L1 & EE & [(-> & _ & EC) | (-> & EF & _)]).
    + assert (Ec := no_carry w0 w1 c true Hne0 ltac:(lia) E). subst c. cbn [b2z b2n] in *.
      destruct (IH w1 (ne_len w0 w1 Hne0 L1) ltac:(lia)) as (w' & j & L' & E' & Hb' & HK' & Q' & R').
      exists w', (j + 1 + j0)%nat. split; [lia|]. split; [lia|]. split; [exact Hb'|]. split; [intro Hok; exact (HK' (okG_step _ _ _ _ E (HK0 Hok)))|]. split; [lia|]. intros l n r.
      replace (Z.to_nat (4 * Z.of_nat (S k))) with (4 + Z.to_nat (4 * Z.of_nat k))%nat by lia. rewrite lpow_add, Str_app_assoc.
      pose proof (wround U w0 T l (3 * j0 + n) ([S0]^^(Z.to_nat (4 * Z.of_nat k)) *> r) HU HT w1 false true E) as R1. cbn [addLast] in R1.
      eapply evstep_trans; [apply R0|]. eapply evstep_trans; [apply progress_evstep; exact R1|].
      replace (3 * (j + 1 + j0) + n)%nat with (3 * j + (3 + (3 * j0 + n)))%nat by lia. apply R'.
    + exfalso. destruct (bfree_or_split w0) as [Hb | (u & v & -> & _)].
      * destruct (rndc_law w0 true w1 c false Hb E) as (_ & Hf & _). discriminate.
      * apply Hb0. apply in_or_app. right. left. reflexivity.
Qed.
Lemma jumpS T (HT : T = tE \/ T = t1) w G : w <> [] -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists X j, length X = length w /\ Ew X = Ew w - Z.of_N G + Z.of_N (G mod 4) /\ ~ In pBp X /\ (okG w -> okG X) /\ (N.of_nat (3 * j) + cellsW X + G mod 4 = cellsW w + G)%N /\
    forall l n rr, cfgR l n (regU U w) (tc T *> [S0]^^(N.to_nat G) *> rr) -[tm]->* cfgR l (3 * j + n) (regU U X) (tc T *> [S0]^^(N.to_nat (G mod 4)) *> rr).
Proof.
  intros Hne H0.
  destruct (wjumpS T HT (N.to_nat (G / 4)) w Hne ltac:(lia)) as (X & j & L & E & Hb & HK & Q & R).
  exists X, j. split; [exact L|]. split; [lia|]. split; [exact Hb|]. split; [exact HK|]. split; [lia|]. intros l n rr.
  replace (N.to_nat G) with (Z.to_nat (4 * Z.of_nat (N.to_nat (G / 4))) + N.to_nat (G mod 4))%nat by lia. rewrite lpow_add, Str_app_assoc. apply R.
Qed.
Lemma markC w G : w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists Z j, length Z = S (length w) /\ Ew Z = 4 * (Ew w - Z.of_N G) + 4 /\
    (N.of_nat (3 * j) + cellsW Z = cellsW w + G)%N /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> rr) -[tm]->* cfgR l (3 * j + n) (regU U Z) (tc tE *> rr).
Proof.
  intros Hne Hb H0.
  destruct (jumpS tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & _ & _ & Q & R).
  exists (X ++ [pb (G mod 4)]), j. split; [rewrite length_app; cbn [length]; lia|].
  split; [rewrite (Ew_pb X _ Hb), E; lia|].
  split; [rewrite (cells_pb X _ Hb); lia|]. intros l n rr.
  pose proof (ident_m U X (G mod 4) l (3 * j + n) rr Hb) as EI. unfold rg in EI. unfold regU. rewrite <- EI. apply R.
Qed.
Fixpoint AnyE (I : Z) (G : N) (hs : list N) : Prop :=
  match hs with
  | [] => True
  | h :: hs' => (G mod 4 <= 2)%N /\ 0 <= I + Z.of_N (G mod 4) /\ AnyE (4 * I + 4 - Z.of_N h) h hs'
  end.
Fixpoint lastG (G : N) (hs : list N) : N := match hs with [] => G | h :: hs' => lastG h hs' end.
Theorem abs_anyC hs : forall w G, w <> [] -> AnyE (Ew w - Z.of_N G) G hs ->
  exists Zf j, length Zf = (length w + length hs)%nat /\
    Ew Zf - Z.of_N (lastG G hs) = absI (Ew w - Z.of_N G) hs /\
    (N.of_nat (3 * j) + cellsW Zf + lastG G hs = cellsW w + G + sumN hs)%N /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
                   cfgR l (3 * j + n) (regU U Zf) (tc tE *> [S0]^^(N.to_nat (lastG G hs)) *> rr).
Proof.
  induction hs as [|h hs IH]; intros w G Hne HA.
  - exists w, 0%nat. cbn [length absI lastG map trainR sumN]. split; [lia|]. split; [reflexivity|].
    split; [lia|intros; apply evstep_refl].
  - cbn [AnyE] in HA. destruct HA as (Hb & H0 & HA).
    destruct (markC w G Hne Hb ltac:(lia)) as (Z & j1 & LZ & EZ & QZ & RZ).
    assert (HZne : Z <> []) by (intro E0; subst Z; discriminate).
    assert (EI : Ew Z - Z.of_N h = 4 * (Ew w - Z.of_N G) + 4 - Z.of_N h) by lia.
    rewrite <- EI in HA.
    destruct (IH Z h HZne HA) as (Zf & j2 & LF & EF & QF & RF).
    exists Zf, (j2 + j1)%nat. cbn [length absI lastG map trainR sumN]. split; [lia|]. split; [rewrite EF, EI; reflexivity|].
    split; [lia|].
    intros l n rr. eapply evstep_trans; [apply RZ|].
    replace (3 * (j2 + j1) + n)%nat with (3 * j2 + (3 * j1 + n))%nat by lia. apply RF.
Qed.
End TE.
Lemma itw_law k : forall W, exists e c : nat, (e <= k)%nat /\
  Ew (itw k W) = Ew W - 4 * Z.of_nat e + Z.of_nat c * 4 ^ Z.of_nat (S (length W)) /\
  (N.of_nat (3 * k) + cellsW (itw k W) + N.of_nat c = cellsW W + 4 * N.of_nat e)%N.
Proof.
  induction k as [|k IH]; intro W.
  - exists 0%nat, 0%nat. cbn [itw]. split; [lia|]. split; lia.
  - cbn [itw]. destruct (IH (rw W)) as (e & c & He & EE & EC). unfold rw in *.
    destruct (rnd W) as [[w1 c1] e1] eqn:E. cbn [fst] in *.
    destruct (rnd_law W w1 c1 e1 E) as (L & E1 & [(-> & _ & C1) | (-> & _ & C1)]); rewrite L in EE; cbn [b2z] in E1.
    + exists (S e), (c + (if c1 then 1 else 0))%nat. split; [lia|]. destruct c1; cbn [b2z b2n] in *; split; lia.
    + exists e, (c + (if c1 then 1 else 0))%nat. split; [lia|]. destruct c1; cbn [b2z b2n] in *; split; lia.
Qed.
Lemma p4_12 n : 12 * Z.of_nat n < 4 ^ Z.of_nat (S n).
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite (p4S (S n)). pose proof (p4pos n). pose proof (p4S n).
  set (X := 4 ^ Z.of_nat (S n)) in *. clearbody X. lia.
Qed.
Lemma itw_cells k W : (k <= 3 * length W)%nat -> Ew (itw k W) <= Ew W ->
  (N.of_nat (3 * k) + cellsW (itw k W) = cellsW W + Z.to_N (Ew W - Ew (itw k W)))%N.
Proof.
  intros Hk HE. destruct (itw_law k W) as (e & c & He & EE & EC).
  pose proof (p4_12 (length W)) as HP.
  assert (Hc : c = 0%nat).
  { destruct c as [|c]; [reflexivity|]. exfalso.
    assert (4 ^ Z.of_nat (S (length W)) <= Z.of_nat (S c) * 4 ^ Z.of_nat (S (length W))) by nia. lia. }
  subst c. lia.
Qed.
Section DBC.
Variable U : list nat.
Theorem db_lawC w G : hok U = true -> w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  12 * Z.of_nat (length w + 2) <= 16 * (Ew w - Z.of_N G) + 16 ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + 2)%nat /\ Ew Z + Z.of_nat ck = 16 * (Ew w - Z.of_N G) + 16 /\
    (ck <= 12 * (length w + 2))%nat /\
    (N.of_nat (3 * k) + cellsW Z = cellsW w + G + 1 + N.of_nat ck)%N /\
    forall g, (ck <= g)%nat ->
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> Db *> [S0]^^g *> rr) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne Hb H0 HS. pose proof (hok_le U HH) as HU.
  destruct (jumpS U HU tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & _ & _ & Q & R).
  set (W := X ++ [pb (G mod 4); pD]).
  assert (LW : length W = (length w + 2)%nat) by (unfold W; rewrite length_app; cbn [length]; lia).
  assert (EW : Ew W = 16 * (Ew w - Z.of_N G) + 16) by (unfold W; rewrite (Ew_pbD X _ Hb), E; lia).
  assert (CW : (cellsW W = cellsW X + G mod 4 + 1)%N) by (unfold W; apply (cells_pbD X _ Hb)).
  assert (HWne : W <> []) by (intro E0; rewrite E0 in LW; cbn in LW; lia).
  pose proof (fun l n r => norm_run false t1 U W l n r HH (or_intror eq_refl) HWne ltac:(rewrite LW, EW; exact HS)) as NR.
  cbv zeta in NR. pose proof (itw_cells (tnorm (3 * length W) W) W) as IC.
  set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *. clearbody k Z.
  destruct (NR 0inf 0%nat 0inf) as (_ & A & B & C & D & F & F2 & _).
  specialize (IC F2 ltac:(lia)).
  exists Z, (k + j)%nat, (ckW W Z). split; [exact A|]. split; [exact B|]. split; [lia|]. split; [lia|]. split; [clear - F F2 LW; lia|].
  split; [unfold ckW in *; lia|].
  intros g Hg l n rr. eapply evstep_trans; [apply R|].
  pose proof (ident_b U X (G mod 4) l (3 * j + n) ([S0]^^g *> rr) Hb) as EI. unfold rg in EI. unfold regU. rewrite EI. fold W.
  replace g with (ckW W Z + (g - ckW W Z))%nat at 1 by (clear - D Hg W;lia). rewrite lpow_add, Str_app_assoc.
  destruct (NR l (3 * j + n)%nat ([S0]^^(g - ckW W Z) *> rr)) as (RN & _). cbn [rin tin] in RN.
  replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by lia. exact RN.
Qed.
End DBC.
Lemma six_mod4 j : ((6 * lin3e0_fastphi.LpF j) mod 4 = 2)%N.
Proof.
  rewrite lin3e0_fastphi.LpF_eq. destruct j as [|j]; [reflexivity|]. rewrite LpN_S.
  replace (6 * (4 * LpN j + 1))%N with (2 + (6 * LpN j + 1) * 4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma AnyE_dts2 p : forall I G c, (G mod 4 <= 2)%N -> 0 <= c -> 4 ^ Z.of_nat p + c <= I ->
  AnyE I G (dtsN p) /\ 1 + c <= absI I (dtsN p) /\ (lastG G (dtsN p) mod 4 <= 2)%N.
Proof.
  induction p as [|p IH]; intros I G c HG Hc HI.
  - cbn [dtsN AnyE absI lastG]. change (4 ^ Z.of_nat 0) with 1 in HI. repeat split; [lia|exact HG].
  - cbn [dtsN AnyE absI lastG]. pose proof (six_LZ p) as E6. rewrite p4S in HI.
    destruct (IH (4 * I + 4 - Z.of_N (6 * lin3e0_fastphi.LpF p)) (6 * lin3e0_fastphi.LpF p)%N c ltac:(rewrite six_mod4; lia) Hc ltac:(lia)) as (A & B & C).
    split; [|split; [exact B|exact C]]. split; [exact HG|]. split; [lia|exact A].
Qed.
Theorem dead_lawC U w G p : hok U = true -> w <> [] -> (G mod 4 <= 2)%N ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (length w + p + 2) <= Ew w - Z.of_N G ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + p + 2)%nat /\
    Ew Z + Z.of_nat ck = 16 * absI (Ew w - Z.of_N G) (dtsN p) + 16 /\
    (ck <= 12 * (length w + p + 2))%nat /\
    (N.of_nat (3 * k) + cellsW Z = cellsW w + G + sumN (dtsN p) + 1 + N.of_nat ck)%N /\
    forall g, (ck <= g)%nat ->
    forall l n rr, cfgR l n (regP U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (dts p) (Db *> [S0]^^g *> rr)) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne HG HI. pose proof (hok_le U HH) as HU.
  destruct (AnyE_dts2 p (Ew w - Z.of_N G) G (12 * Z.of_nat (length w + p + 2)) HG ltac:(lia) HI) as (HA & HB & HC).
  destruct (abs_anyC U HU (dtsN p) w G Hne HA) as (Zf & j1 & LF & EF & QF & RF). rewrite dtsN_length in LF.
  assert (HZne : Zf <> []) by (intro E0; subst Zf; destruct w; [congruence|discriminate]).
  set (Gf := lastG G (dtsN p)) in *.
  destruct (db_lawC U Zf Gf HH HZne HC ltac:(lia) ltac:(rewrite LF; lia))
    as (Z & k & ck & A1 & A2 & A3 & A4 & A5 & A6 & R).
  exists Z, (k + j1)%nat, ck. rewrite LF in A3, A5. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [(clear - A4 EF Gf;lia)|].
  split; [exact A5|]. split; [(clear - A6 Gf QF;lia)|]. intros g Hg l n rr.
  rewrite <- dts_dtsN. eapply evstep_trans; [apply RF|].
  replace (3 * (k + j1) + n)%nat with (3 * k + (3 * j1 + n))%nat by (clear;lia). apply R. exact Hg.
Qed.
Local Open Scope nat_scope.
Lemma end_any w G :
 w <> [] -> (G mod 4 <= 2)%N -> (1 <= Ew w - Z.of_N G)%Z ->
 exists X k, length X = length w+2 /\
   Ew X = (16 * (Ew w - Z.of_N G) + 16)%Z /\
   forall l n rr, cfgR l n (regU [0] w) ([S0]^^(N.to_nat G) *> Db *> rr) -[tm]->*
     cfgR l (3*k+n) (regP [0] X) (tc t1 *> rr).
Proof.
 intros A B C.
 destruct (jumpS [0] ltac:(repeat constructor) tE (or_introl eq_refl) w G A ltac:(lia))
   as (Y & j & L & E & _ & _ & _ & R).
 exists (Y ++ [pb (G mod 4);pD]),j. split; [rewrite length_app; cbn [length]; lia|].
 split; [rewrite Ew_pbD by lia; lia|].
 intros l n r. eapply evstep_trans; [exact (R l n (Db *> r))|].
 pose proof (ident_b [0] Y (G mod 4) l (3*j+n) r ltac:(lia)) as T.
 unfold rg in T. unfold regU. rewrite T. apply evstep_refl.
Qed.
End lin3e98_train.

Module lin3e60_c0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d24_leftend
 lin3r20_round lin3s7_blk lin3e15_psi lin3e15_cross lin3e17_val lin3e22_aend lin3e22_fam lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e50_btrain
 lin3e51_blife lin3e51_wake lin3e51_wakef.
Lemma tail_train q r : mk6 *> retS (dstk q) (rs [T0] ([S1] *> r)) = trainR (dts (S q)) (Db *> r).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [dstk]. rewrite retS_app. cbn [retS]. rewrite Nat.sub_diag. cbn [lpow Str_app app].
  change (dts (S (S q))) with (6 * Lp (S q) :: dts (S q)). cbn [trainR]. rewrite <- IH.
  replace (lin3r6_desc.gtok (S q) - 2) with (6 * Lp (S q)) by (unfold lin3r6_desc.gtok; lia).
  reflexivity.
Qed.
Lemma dts_dtsN q : map N.to_nat (dtsN q) = dts q.
Proof.
  induction q as [|q IH]; [reflexivity|]. cbn [dtsN dts map]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq. f_equal. lia.
Qed.
Lemma some_inj {A} (a b : A) : Some a = Some b -> a = b.
Proof. intro H. injection H. auto. Qed.
Local Open Scope N_scope.
Lemma aend0_out p k0 jw x G g l rr : win0 p k0 jw x = true -> x < 2 * p4 (S p) -> 6 <= G -> 4100 <= g ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z ->
  (1 <= p)%nat /\ AEndOut p true (wFresh (S p)) G 2 g l rr.
Proof.
  unfold win0. intros HW Hxlt HG Hg ET.
  apply andb_prop in HW as [HW H8]. apply andb_prop in HW as [HW H7]. apply andb_prop in HW as [HW H6].
  apply andb_prop in HW as [HW H5]. apply andb_prop in HW as [HW H4]. apply andb_prop in HW as [HW H3].
  apply andb_prop in HW as [H1' H2].
  apply Nat.leb_le in H1'. apply Nat.leb_le in H2. apply Nat.leb_le in H3. apply N.leb_le in H4. apply N.eqb_eq in H5.
  apply negb_true_iff in H6. apply N.eqb_neq in H6. apply okb_ok in H7.
  destruct (rev (lowW x jw)) as [|[] [|[] rw1]] eqn:ER; try discriminate.
  destruct (lin3e15_cross.okGS (rev rw1 ++ [pA; pDp])) as [[l0 sl0]|] eqn:EK; [|discriminate].
  apply N.leb_le in H8.
  assert (EW : lowW x jw = rev rw1 ++ [pB; pA]).
  { rewrite <- (rev_involutive (lowW x jw)), ER. cbn [rev]. rewrite <- app_assoc. reflexivity. }
  destruct (fresh_reg (S p) ltac:(clear;lia)) as (ERg & Hw & Lw & H1).
  split; [(clear - H1' H2 H3 H6 HG;lia)|].
  exact (e22_aend0 p k0 jw x H1' H2 H3 H4 H5 Hxlt H6 true _ G 2 g l rr (rev rw1) l0 sl0 H7 EW EK H8 Hw Lw H1 HG Hg ET).
Qed.
Local Close Scope N_scope.
Theorem cycle0_gen p KAc KBc gA0 gB0 NA NB0 n0 G Fb R X : 1 <= p -> Forall (le 2) KAc -> Forall (le 2) KBc -> Fin X ->
  MemoAf p KAc KBc gA0 NA -> MemoB0f p KAc KBc gA0 gB0 NB0 ->
  Start p KAc G Fb R -[tm]->+ lin3w_wipe.CHr 0inf (KAc ++ KA) (repeat Tp (S n0)) X ->
  NB0 <= n0 -> NA <= gd p ->
  (Kd p <= Z.of_nat (n0 - (S (mA p gA0 gB0 0) - gB0)) - Uout p)%Z ->
  Start p KAc G Fb R -[tm]->+
  SA p KAc gA0 gB0 0 (Z.to_N (Z.of_nat (n0 - (S (mA p gA0 gB0 0) - gB0)) - Uout p - Kd p)) X.
Proof.
  intros Hp HKA HKB HX MA MB W1 HNB HNA HKd.
  set (dB := S (mA p gA0 gB0 0) - gB0) in *.
  set (y := (Z.of_nat (n0 - dB) - Uout p)%Z) in *.
  pose proof (ret_run KAc (repeat Tp (S n0)) X HKA eq_refl) as W2. rewrite rs_tl0_rep in W2.
  pose proof (MB n0 X HX HNB) as W3. fold dB in W3.
  pose proof (lin3m1_shed.train_free_x p y (n0 - dB) 0inf [] (KBc ++ KA) 2 X Hp (Forall_nil _)
                ltac:(unfold y; lia) HKd) as W4.
  cbn [app] in W4.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W4. cbn [hd tl lin3w_episodes.fw fold_left] in W4.
  rewrite (rs_tl0_rep 6) in W4. change lin3d27_death.Ddeath with Dd in W4. rewrite death_tail in W4.
  change (6 * Lp p) with (gd p) in W4.
  set (Y := trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (y - Kd p)) *> X)) in *.
  assert (HY : Fin Y) by (apply Fin_trainR, Fin_app, Fin_pow, HX).
  pose proof (ret_run KBc (repeat Tp (S (gd p - 1))) ([S0] *> Y) HKB eq_refl) as W5. rewrite rs_tl0_rep in W5.
  assert (Egd : 1 <= gd p) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  assert (E0 : [S0]^^(gd p - 1) *> [S0] *> Y = [S0]^^(gd p) *> Y).
  { replace (gd p) with (S (gd p - 1)) at 2 by lia.
    change ([S0] *> Y) with (S0 >> Y). rewrite lin3w_episodes.zeros_snoc'. reflexivity. }
  rewrite E0 in W5.
  pose proof (MA (gd p) Y HY HNA) as W6.
  eapply progress_trans; [exact W1|].
  eapply progress_evstep_trans; [exact W2|].
  eapply evstep_trans; [exact W3|].
  apply progress_evstep.
  eapply progress_trans; [exact W4|].
  eapply progress_evstep_trans; [exact W5|].
  unfold lin3e23_body.SA. cbn [seq map app trainR].
  replace (N.to_nat (Z.to_N (y - Kd p))) with (Z.to_nat (y - Kd p)) by (clear - y;lia).
  exact W6.
Qed.
Local Open Scope Z_scope.
Lemma Fin_fzB Pb v : Fin v -> Fin (fzB Pb v).
Proof. intro H. unfold fzB. apply (Fin_app (repeat S1 7)). rewrite rs_flat. apply Fin_app. exact H. Qed.
End lin3e60_c0.

Module lin3e51_sweepb.
Import lin3s7_blk.
Local Open Scope N_scope.
Lemma cellsW_le3 w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
End lin3e51_sweepb.

Module lin3e58_split.
Import lin3t_round lin3b1_jump lin3e50_sweep lin3e58_eb.
Local Open Scope nat_scope. Local Open Scope N_scope.
Definition lifeNeed (st1 : rst) : N :=
  let '(Fm, rho, n) := st1 in match Fm with FE q t1 => usedFN Fm rho rho + cOvN q | _ => 0 end.
End lin3e58_split.

Module lin3e98_case.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_any lin3e48_abse lin3e82_word lin3e50_sweep
 lin3e51_wakef lin3e90_mark lin3e98_train lin3e58_eb lin3r20_round lin3c3_marker.
Local Open Scope Z_scope.
Lemma usedFN_E_t1 P s k : (s <= LpN P - 1)%N -> (k <= s)%N -> usedFN (FE P t1) s k = usedFN (FE P tE) s k.
Proof.
  intros Hs Hk. unfold usedFN.
  pose proof (cells_fam (FE P t1) s (or_intror eq_refl) Hs) as A1. pose proof (cells_fam (FE P t1) (s - k) (or_intror eq_refl) ltac:(cbn [maxSN]; lia)) as A2.
  pose proof (cells_fam (FE P tE) s (or_introl eq_refl) Hs) as A3. pose proof (cells_fam (FE P tE) (s - k) (or_introl eq_refl) ltac:(cbn [maxSN]; lia)) as A4.
  cbn [baseF hdF rrF levF isOdd tlen] in A1, A2, A3, A4. lia.
Qed.
Theorem life_val q Z : okG Z -> length Z = q ->
  Z.of_N (usedFN (FE q t1) (idx Z) (idx Z)) = Ew Z + 2 * Z.of_nat q + Z.of_N (gB q 0).
Proof.
  intros Hok HL. destruct (okG_blk Z Hok) as (_ & Hlt & B). rewrite HL in Hlt, B.
  rewrite usedFN_E_t1 by lia. rewrite (lin3e22_aend.psiE_life q (idx Z) Hlt), B, Ew_Ev. reflexivity.
Qed.
Corollary lifeNeed_val q Z n : okG Z -> length Z = q ->
  Z.of_N (lin3e58_split.lifeNeed (FE q t1, idx Z, n)) = Ew Z + 2 * Z.of_nat q + Z.of_N (gB q 0) + Z.of_N (cOvN q).
Proof. intros Hok HL. cbn [lin3e58_split.lifeNeed]. rewrite N2Z.inj_add, (life_val q Z Hok HL). reflexivity. Qed.
Lemma window q : Z.of_N (gB q 0) + Z.of_N (cOvN q) <= 3 * Z.of_nat q + 4.
Proof.
  unfold gB, cOvN. pose proof (lin3e51_sweepb.cellsW_le3 (blkN q 0)) as H. rewrite blkN_length in H.
  destruct (snd (rnd (blkFast q 0))); lia.
Qed.
Theorem win_law Z G (h : nat) : Z <> [] -> (G mod 4 = 1)%N ->
  let q := length Z in let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  exists Z1 k c, okG Z1 /\ (1 <= idx Z1)%N /\ length Z1 = S q /\ Ew Z1 + Z.of_nat c = 4 * I + 28 /\ (c <= 32 * q + 28)%nat /\
    (exists m, c = 4 * m)%nat /\
    forall l n r, cfgR l n (regP [] Z) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> r) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z1) (tc t1 *> [S0]^^(h - c) *> r).
Proof.
  intros Hne HG q I H1 H2 Hh.
  destruct (jumpS [] (Forall_nil _) t1 (or_intror eq_refl) Z G Hne ltac:(rewrite HG; fold I; lia)) as (X & j0 & LX & EX & _ & _ & _ & R0).
  rewrite HG in EX, R0. fold I in EX. change (Z.of_N 1) with 1 in EX. change (N.to_nat 1) with 1%nat in R0.
  destruct (marker_t1_g1_law [] X eq_refl ltac:(rewrite LX, EX; fold q; lia) ltac:(rewrite LX, EX; fold q; lia))
    as (Z1 & k1 & c & A1 & A2 & A3 & A4 & A5 & R1).
  rewrite LX in A3, A5. fold q in A3, A5. unfold Eh in A4. cbn [hv] in A4. rewrite EX in A4.
  destruct (Ew_mod4 Z1) as [m1 E1].
  exists Z1, (k1 + j0)%nat, c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [lia|]. split; [exact A5|].
  split; [exists (Z.to_nat (I + 7 - m1)); lia|].
  intros l n r. eapply evstep_trans; [apply R0|].
  assert (ES : [S0]^^h *> r = [S0]^^c *> [S0]^^(h - c) *> r).
  { rewrite <- Str_app_assoc, <- lpow_add. f_equal. f_equal. lia. }
  rewrite ES. replace (3 * (k1 + j0) + n)%nat with (3 * k1 + (3 * j0 + n))%nat by (clear;lia). apply R1.
Qed.
Theorem win_rden q Z n G h : okG Z -> length Z = q -> (1 <= q)%nat -> (G mod 4 = 1)%N ->
  let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * N.of_nat q + 28 <= h)%N ->
  exists Z1 n1 c, okG Z1 /\ (1 <= idx Z1)%N /\ length Z1 = S q /\ Ew Z1 + Z.of_N c = 4 * I + 28 /\ (c <= 32 * N.of_nat q + 28)%N /\
    (c mod 4 = 0)%N /\
    Z.of_N (lin3e58_split.lifeNeed (FE (S q) t1, idx Z1, n1)) = 4 * I + 28 - Z.of_N c + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (cOvN (S q)) /\
    forall l r, rden (FE q t1, idx Z, n) l ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->*
                rden (FE (S q) t1, idx Z1, n1) l ([S0]^^(N.to_nat (h - c)) *> r).
Proof.
  intros Hok HL Hq HG I H1 H2 Hh.
  assert (Hne : Z <> []) by (intro E0; subst Z; cbn in HL; lia).
  pose proof (win_law Z G (N.to_nat h) Hne HG) as WL. cbv zeta in WL. rewrite HL in WL. fold I in WL.
  destruct (WL H1 H2 ltac:(lia)) as (Z1 & k & c & A1 & A2 & A3 & A4 & A5 & (m & A6) & R).
  exists Z1, (N.of_nat (3 * k + N.to_nat n)), (N.of_nat c).
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [rewrite nat_N_Z; exact A4|]. split; [lia|].
  split; [rewrite A6; replace (N.of_nat (4 * m)) with (N.of_nat m * 4)%N by lia; apply N.Div0.mod_mul|].
  split; [rewrite (lifeNeed_val (S q) Z1 _ A1 A3), nat_N_Z; lia|].
  intros l r. unfold rden.
  destruct (regE_phi q Z Hok HL) as [E1 E2]. rewrite E1, E2.
  destruct (regE_phi (S q) Z1 A1 A3) as [E3 E4]. rewrite E3, E4.
  replace (N.to_nat (h - N.of_nat c)) with (N.to_nat h - c)%nat by lia. rewrite Nat2N.id. exact (R l (N.to_nat n) r).
Qed.
Theorem eb_rden q Z n G h : okG Z -> length Z = q -> (1 <= q)%nat -> (G mod 4 = 1)%N ->
  let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * N.of_nat q + 28 <= h)%N ->
  let need := 4 * I + 28 + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (cOvN (S q)) in
  need <= Z.of_N h ->
  exists Zc, forall l K r,
    rden (FE q t1, idx Z, n) (ls l K) ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_N h - need)) *> r)).
Proof.
  intros Hok HL Hq HG I H1 H2 Hh need HB.
  destruct (win_rden q Z n G h Hok HL Hq HG H1 H2 Hh) as (Z1 & n1 & c & A1 & A2 & A3 & A4 & A5 & A6 & A7 & R). fold I in A4, A7.
  destruct (okG_blk Z1 A1) as (_ & Hlt & _). rewrite A3 in Hlt.
  exists (N.to_nat (3 * idx Z1 + n1 + 4)). intros l K r.
  eapply evstep_progress_trans; [apply R|]. unfold rden. cbn [lin3e58_split.lifeNeed] in A7.
  pose proof (ovf1 q (idx Z1) l K n1 (Z.to_N (Z.of_N h - need)) r Hq Hlt) as RO.
  replace (snd (phiFN (FE (S q) t1) (idx Z1))) with t1 by (symmetry; apply (regE_phi (S q) Z1 A1 A3)).
  replace (N.to_nat (usedFN (FE (S q) t1) (idx Z1) (idx Z1) + cOvN (S q) + Z.to_N (Z.of_N h - need))) with (N.to_nat (h - c)) in RO by (unfold need; (clear - A5 A7 H1 HB HG Hh Hq I need;lia)).
  replace (N.to_nat (Z.to_N (Z.of_N h - need))) with (Z.to_nat (Z.of_N h - need)) in RO by (clear - need;lia). exact RO.
Qed.
End lin3e98_case.

Module lin3e121_c0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r19_jump lin3r20_round lin3s7_blk lin3r13_psi
 lin3e9_unit lin3e15_psi lin3e17_val lin3e17_ddj lin3e22_aend lin3e22_fam lin3e23_seq lin3e48_abse lin3e49_te lin3e50_btrain lin3e51_wakef lin3e58_eb
 lin3e60_c0 lin3e17_any lin3e98_train.
Local Open Scope Z_scope.
Definition c0cost (p q : nat) (x Fb : N) : Z :=
  let PF := (2 * p + 4 + q + 2)%nat in
  16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 - Z.of_N (baseF (FE PF t1)) + 2 * Z.of_nat PF
  + Z.of_nat (cellsFN (FE PF t1) 0) + Z.of_N (cOvN PF).
Definition c0n0 (p q : nat) (x G Fb : N) : Z :=
  16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat (q + 2) + (aOf p x G - EvEOf p x)
  + Z.of_N (Fb - 4) + Z.of_N (sumN (dtsN q)).
Theorem c0_law p k0 jw x G Fb q (g : N) :
  win0 p k0 jw x = true -> (x < 2 * p4 (S p))%N -> (6 <= G)%N -> (4100 <= Fb)%N ->
  Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)) ->
  ((Fb - 4) mod 4 <= 2)%N ->
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x - Z.of_N (Fb - 4) ->
  c0cost p q x Fb <= Z.of_N g ->
  forall l K rr,
  4 <= c0n0 p q x G Fb /\
  cfgR (ls l K) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
       (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (p - 1))
          (Dd *> [S0]^^(N.to_nat Fb) *> trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr))) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (Z.to_nat (c0n0 p q x G Fb)))
    (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x Fb)) *> rr)).
Proof.
  intros HW Hx HG HFb ET Hmod HI Hcost l K rr.
  set (rr1 := trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)).
  destruct (aend0_out p k0 jw x G Fb (ls l K) rr1 HW Hx HG HFb ET) as (Hp & u & nE & Hu & Lu & HE & EZ & EQ & R).
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & H1).
  destruct (e22_value p true (wFresh (S p)) u G 2 nE Hp Hw Lw Hu Lu HE EZ EQ) as (V1 & V2 & _ & _).
  rewrite ET in V1. change (Z.of_nat (hdd true)) with 0 in V1, V2. change (Z.of_nat 2) with 2 in V2.
  assert (EE : Ev (wEof true u) = EvEOf p x).
  { unfold EvEOf. apply Z.div_unique_exact; [(clear;lia)|]. rewrite V1. ring. }
  assert (LE : length (wEof true u) = (2 * p + 4)%nat) by (rewrite wE_length, Lu; (clear - HFb HG Hp Lw;lia)).
  set (w := wEof true u) in *.
  assert (Hne : w <> []) by (intro E0; rewrite E0 in LE; cbn in LE; (clear - HFb HG Hp LE Lu; lia)).
  assert (EwE : Ew w = EvEOf p x) by (rewrite <- Ew_Ev; exact EE).
  destruct (dead_lawC [] w (Fb - 4) q eq_refl Hne Hmod ltac:(rewrite LE, EwE; exact HI))
    as (Z & k & ck & A1 & A2 & A3 & A4 & A5 & A6 & RD).
  rewrite LE in A3, A5. rewrite EwE in A4.
  set (PF := (2 * p + 4 + q + 2)%nat) in *.
  set (A := absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q)) in *.
  destruct (okG_blk Z A1) as (HfZ & HltZ & _). rewrite A3 in HltZ.
  assert (HF : famOK (FE PF t1)) by (right; reflexivity).
  pose proof (used_psi (FE PF t1) (idx Z) (idx Z) HF ltac:(cbn [maxSN]; (clear - A2 HFb HG HltZ Hp PF; lia)) (N.le_refl _)) as UP.
  rewrite N.sub_diag in UP.
  pose proof (psiE_G PF Z A1 A3) as PZ. rewrite PZ in UP.
  unfold psi in UP at 1. change (Z.of_N 0) with 0 in UP.
  rewrite Ew_Ev in UP.
  pose proof (idx3 Z HfZ) as I3Z. rewrite A3, Ew_Ev in I3Z.
  pose proof (idx3 w (proj1 (okG_blk w HE))) as I3w. rewrite LE, EE in I3w.
  set (used := usedFN (FE PF t1) (idx Z) (idx Z)) in *.
  assert (Ecost : Z.of_nat ck + Z.of_N used + Z.of_N (cOvN PF) = c0cost p q x Fb).
  { unfold c0cost. cbv zeta. fold PF A. (clear - A A4 HFb HG Hp PF UP used; lia). }
  set (g' := Z.to_N (Z.of_N g - c0cost p q x Fb)).
  assert (Eg : (N.to_nat g - ck)%nat = N.to_nat (used + cOvN PF + g')) by (unfold g'; (clear - Ecost HFb HG Hcost Hp PF used; lia)).
  assert (En0 : c0n0 p q x G Fb = Z.of_N (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)).
  { unfold c0n0. fold A. unfold aOf. (clear - A A4 A6 EE HFb HG Hp I3Z I3w PF V2 w; lia). }
  split; [rewrite En0; (clear - A A2 A3 A4 A6 EE ET En0 HFb HG Hp I3Z I3w Lw PF V1 w; lia)|].
  rewrite ER. replace (lin3d32_climb.hc (p - 1)) with (map N.to_nat (dtsN p))
    by (replace p with (S (p - 1)) at 1 by (clear - Eg HFb HG Hp Lw PF g' used; lia); apply hc_dts).
  eapply progress_trans; [exact R|].
  rewrite (regET_phi (2 * p + 4) w HE LE).
  pose proof (RD (N.to_nat g) ltac:((clear - Ecost Eg HFb HG Hcost Hp PF g' used; lia)) (ls l K) (N.to_nat nE) rr) as R2.
  unfold rr1. rewrite <- dts_dtsN in R2.
  eapply evstep_progress_trans; [exact R2|].
  pose proof (ovf1 (2 * p + 5 + q) (idx Z) l K (N.of_nat (3 * k + N.to_nat nE)) g' rr ltac:((clear - HFb HG Hp; lia))
                ltac:(replace (S (2 * p + 5 + q)) with PF by (unfold PF; (clear; lia)); exact HltZ)) as R3.
  replace (S (2 * p + 5 + q)) with PF in R3 by (unfold PF; (clear; lia)).
  destruct (regE_phi PF Z A1 A3) as [E1 _]. rewrite E1 in R3.
  rewrite Eg. fold used in R3. rewrite Nat2N.id in R3.
  rewrite En0. replace (Z.to_nat (Z.of_N (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)))
    with (N.to_nat (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)) by (clear - A A2 A3 A4 A6 EE ET En0 HFb HG Hp I3Z I3w Lw PF V1 w; lia).
  replace (Z.to_nat (Z.of_N g - c0cost p q x Fb)) with (N.to_nat g') by (unfold g'; (clear; lia)).
  exact R3.
Qed.
Lemma base_cells PF : (1 <= PF)%nat ->
  Z.of_nat (cellsFN (FE PF t1) 0) - Z.of_N (baseF (FE PF t1)) = Z.of_N (gB PF 0).
Proof.
  intro HP.
  assert (H0 : (0 < LpN PF)%N) by (destruct PF as [|P]; [lia|]; rewrite LpN_S; lia).
  set (Z := blkN PF 0).
  assert (A1 : okG Z) by (apply blk_okG; exact H0).
  assert (A3 : length Z = PF) by apply blkN_length.
  assert (I0 : idx Z = 0%N) by (apply idx_blkN; exact H0).
  assert (HF : famOK (FE PF t1)) by (right; reflexivity).
  pose proof (used_psi (FE PF t1) (idx Z) (idx Z) HF ltac:(cbn [maxSN]; lia) (N.le_refl _)) as UP.
  rewrite N.sub_diag in UP.
  pose proof (psiE_G PF Z A1 A3) as PZ. rewrite PZ in UP.
  unfold psi in UP at 1. change (Z.of_N 0) with 0 in UP.
  pose proof (lin3e98_case.life_val PF Z A1 A3) as LV. rewrite <- Ew_Ev in LV. lia.
Qed.
Lemma c0cost_gB p q x Fb : let PF := (2 * p + 4 + q + 2)%nat in
  c0cost p q x Fb = 16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat PF + Z.of_N (gB PF 0) + Z.of_N (cOvN PF).
Proof. intro PF. unfold c0cost. cbv zeta. fold PF. pose proof (base_cells PF ltac:(unfold PF; lia)). lia. Qed.
Lemma c0cost_bnd p q x Fb : let PF := (2 * p + 4 + q + 2)%nat in
  let A := absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) in
  16 * A + 16 + 2 * Z.of_nat PF <= c0cost p q x Fb <= 16 * A + 16 + 5 * Z.of_nat PF + 4.
Proof.
  intros PF A. rewrite c0cost_gB. cbv zeta. fold PF A. pose proof (lin3e98_case.window PF). lia.
Qed.
Lemma c0cost_pos p q x Fb :
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x - Z.of_N (Fb - 4) -> 0 < c0cost p q x Fb.
Proof.
  intro HI. destruct (AnyE_dts2 q (EvEOf p x - Z.of_N (Fb - 4)) 0%N (12 * Z.of_nat (2 * p + 4 + q + 2)) ltac:(cbn; lia) ltac:(lia) HI) as (_ & B & _).
  pose proof (c0cost_bnd p q x Fb) as H. cbv zeta in H. lia.
Qed.
End lin3e121_c0.

Module lin3e131_frzv3.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3c1_entry lin3c2_coll lin3e51_blife
 lin3e51_wake lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz.
Lemma c_f11_2 : forall l r, l {{B}}> [1;1;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f11_3 : forall l r, l {{B}}> [1;1;0;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f011_2 : forall l r, l {{B}}> [0;1;1;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f011_3 : forall l r, l {{B}}> [0;1;1;0;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Local Open Scope nat_scope.
Lemma fcontact l gg L K Y r : l <= 1 -> 2 <= gg <= 3 ->
  CBr L K [] (tc (tailOf l) *> [S0]^^gg *> [S1]^^7 *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls L ((l + gg + 4) :: K)) 2) [3] Y r.
Proof.
  intros Hl Hg. eapply evstep_trans; [|apply st_T1r].
  assert (C : (l = 0 \/ l = 1) /\ (gg = 2 \/ gg = 3)) by lia. destruct C as [[-> | ->] [-> | ->]];
    unfold CBr, base; cbn [tailOf tc rs rc ls lpow Str_app app Nat.add].
  - exact (c_f11_2 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f11_3 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f011_2 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f011_3 (ls L K) ([S1;S1;S1] *> rs Y r)).
Qed.
Lemma ls_appL l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Lemma BlifeT p Y l gg : 1 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) -> l <= 1 -> 2 <= gg <= 3 ->
  forall L K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr L K [] (tc (tailOf l) *> [S0]^^gg *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr L (dstk p ++ (l + gg + 4) :: K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY Hl Hg L K N g r HN. pose proof (Lp_pos p) as HL.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HG. unfold clO in BD.
  set (D := N - c).
  replace (N + g) with (c + (D + g)) by lia. rewrite (zeros_add c (D + g)).
  eapply evstep_trans; [apply (fcontact l gg L K Y _ Hl Hg)|].
  eapply evstep_trans; [exact (after_gadget (base (ls L ((l + gg + 4) :: K)) 2) Y tE _ tE c ([S0]^^(D + g) *> r) Hc)|].
  eapply evstep_trans; [exact (Bdesc p Hp (ls L ((l + gg + 4) :: K)) D g r ltac:(unfold clO, D; lia))|].
  unfold CHr. rewrite ls_appL. apply evstep_refl.
Qed.
Lemma vend_s lo l Ks Kc L R : Vend lo l Ks Kc -> CBr L Ks [] (tc (tailOf lo) *> R) -[tm]->* CBr L (stkL Kc) [] (tc (tailOf l) *> R).
Proof.
  intros [[-> ->]|(-> & -> & pp & K & -> & ->)]; [apply evstep_refl|]. change (tc (tailOf 2) *> R) with ([S0;S0] *> (tc (tailOf 0) *> R)).
  change (stkL (0 :: pp :: K)) with (2 :: (2 + pp) :: stkL K). apply st_merge_end.
Qed.
Definition mv3 (n P : nat) : nat := 2 * (n + 1) * (P + 6).
Lemma dn_v3 l gg K1c P : l <= 1 -> 2 <= gg <= 3 -> AK (0 :: l :: K1c) -> (12 <= fst (st (0%nat :: l :: K1c)))%Z ->
  potD 1 (rev (0 :: l :: K1c)) <= P ->
  Inv (rev K1c ++ [l + gg + 2]) /\ (2 * fs (rev K1c ++ [(l + gg + 2)%nat]) = snd (st (0%nat :: l :: K1c)) + 2 * Z.of_nat gg + 3)%Z /\
  potD 1 (rev K1c ++ [l + gg + 2]) <= mv3 (length K1c) P.
Proof. intros Hl Hg HA H1 HP. pose proof (hf_spec (l + gg + 2)). unfold mv3. dig K1c [l + gg + 2] P HP. Qed.
(* Any object that a V register wakes behind 2 or 3 blanks (stack); the three words are instances *)
Section ObjV.
Variables (obj beh : side -> side) (N : nat).
Hypothesis STACK : forall l gg D L m r, l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> obj r) -[tm]->* cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^N *> beh r).
Lemma objV_core B0 lo P0 gg : lo <= 2 -> 2 <= gg <= 3 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (12 <= fst (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j Dn, Inv Dn /\ (2 * fs Dn = snd (fin (B0 ++ [lo; 0%nat])) + 2 * Z.of_nat gg + 3)%Z /\ length Dn = length B0 + 1 /\
    potD 1 Dn <= mv3 (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: Dn)) ([S0]^^(N) *> beh r).
Proof.
  intros Hlo Hg HS1 HS2 HS3.
  destruct (preV_end [] B0 lo P0 ltac:(constructor) Hlo HS1 HS2) as (j & l & K1c & B' & lo' & Ks & _ & [Hl _] & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  cbn [app rev] in B5, B6, R1. rewrite app_nil_r in B6. rewrite <- B2 in HS3.
  destruct (dn_v3 l gg K1c P0 Hl Hg B1 HS3 B4) as (I1 & I2 & I3).
  exists (1 + j), (rev K1c ++ [l + gg + 2]). split; [exact I1|]. split; [rewrite I2, B2; reflexivity|].
  split; [rewrite length_app, length_rev; cbn [length]; lia|]. split; [rewrite <- B3; exact I3|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  change (enc (2 :: B')) with (Tp :: T1 :: enc B').
  eapply evstep_trans; [apply progress_evstep, st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ B5)|].
  eapply evstep_trans; [apply (vend_s _ _ _ _ _ _ B6)|].
  rewrite stkL_stk.
  eapply evstep_trans; [apply (STACK l gg (1 :: rev K1c) l0 (3 + (3 * j + n)) r Hl Hg); discriminate|].
  cbn [inc_head app]. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia. apply evstep_refl.
Qed.
Theorem objV_g23_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hg Hh HX HE HS HR. destruct (regV_form X HX) as (B & lo & ED & Hlo & LB0 & EV & ET).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  rewrite ED, app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ B) = 2 * length X).
  { cbn [app length]. lia. }
  destruct (objV_core ([h] ++ B) lo (length X) gg Hlo Hg S1 S2
              ltac:(h01 h; lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] Dn (mv3 (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(lia) LX ltac:(h01 h; lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 F2 S3 S4;lia)|]. split; [lia|].
  intros l0 n r. rewrite EV, ET.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N) with (c + (N - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem objV_g23_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hg LX HE HS HR. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (regV_form X HX) as (B & lo & ED & Hlo & LB0 & EV & ET).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  rewrite ED in S1, S2, S3, S4.
  assert (LB : length B = 2 * length X - 1).
  { cbn [app length]. lia. }
  destruct (objV_core B lo (length X) gg Hlo Hg S1 S2 ltac:(clear - HE S3;lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c tE Dn (mv3 (2 * S (length X') - 1) (S (length X'))) (length X') (or_introl eq_refl) F1 F4
              ltac:(clear - F2 F3 LX S3 S4;lia) ltac:(clear - LX;lia) ltac:(clear - F2 HS Hg S4;lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EV, ET.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N) with (c + (N - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End ObjV.
Section FrzV3.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Lemma v3_stack l gg D L m r : l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehind p g r).
Proof.
  intros Hl Hg HD. unfold fzB.
  eapply evstep_trans; [exact (BlifeT p (fzr p) l gg Hp (fzr_eq p) Hl Hg (base L m) (stk D) N g r HN)|].
  assert (HW : walk (dstk p ++ (l + gg + 4) :: stk D) [T1] = Some (enc (inc_head D ++ [l + gg + 2]) ++ wtl p)).
  { rewrite walk_app, walk_dstk.
    assert (C : l + gg = 2 \/ l + gg = 3 \/ l + gg = 4) by lia.
    replace (l + gg + 4) with (l + gg + 4 + 0) by lia. replace (l + gg + 2) with (l + gg + 2 + 0) by lia.
    destruct C as [-> | [-> | ->]]; cbn [Nat.add walk Nat.leb nz andb]; unfold wstep; cbn [Nat.sub tl0 repeat app];
      (rewrite walk_stk by (try exact HD; reflexivity)); rewrite enc_app, <- app_assoc; reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold cfgR, CHr, fbehind. rewrite rs_app, rs_wtl. apply evstep_refl.
Qed.
Theorem frozen_V_g23_law_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (objV_g23_hd _ _ _ v3_stack gg h X). Qed.
Theorem frozen_V_g23_law_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (objV_g23_nil _ _ _ v3_stack gg X). Qed.
End FrzV3.
End lin3e131_frzv3.

Module lin3z07_low.
Import lin3t_round lin3b1_jump lin3d14_kappa lin3d16_comp lin3e35_kap lin3e35_cst.
Local Open Scope N_scope.
Lemma SW_kapG n : (1<=n)%nat -> N.of_nat (SW n)=kapG 1 n.
Proof.
 intro H. pose proof (cells0_gen n H) as A. pose proof (cellsFN_eq (FO n t1) 0) as B. change (N.of_nat 0) with 0 in B.
 rewrite B,cells_FO0,tlen_t1 in A. lia.
Qed.
End lin3z07_low.
