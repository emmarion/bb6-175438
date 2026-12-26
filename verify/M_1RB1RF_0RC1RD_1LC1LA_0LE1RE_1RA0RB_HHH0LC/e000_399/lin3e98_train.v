From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e49_te lin3e50_btrain lin3s7_blk lin3s7_cells lin3e15_psi lin3e17_word lin3e17_val lin3e17_any lin3e48_abse lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e51_wake lin3e51_wakef lin3e51_vseg.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Lemma wnormX T (HT : T = tE \/ T = t1) : forall m w, (N.to_nat (nfrz w) <= m)%nat -> w <> [] -> 0 <= Ew w ->
  exists w' j, length w' = length w /\ Ew w' = Ew w /\ ~ In pBp w' /\
    forall l n r, cfgR l n (regU U w) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Proof.
  induction m as [|m IH]; intros w Hm Hne H0; destruct (rnd w) as [[w1 c] e] eqn:E;
    destruct (rnd_law w w1 c e E) as (L & EE & [(-> & Hb & EC) | (-> & EF & EC)]);
    try (exists w, 0%nat; repeat split; try assumption; intros; apply evstep_refl).
  - lia.
  - assert (Ec := no_carry w w1 c false Hne H0 E). subst c. cbn [b2z b2n] in *.
    destruct (IH w1 ltac:(lia) (ne_len w w1 Hne L) ltac:(lia)) as (w' & j & L' & E' & Hb' & R').
    exists w', (S j). split; [lia|]. split; [lia|]. split; [exact Hb'|]. intros l n r.
    pose proof (wround U w T l n r HU HT w1 false false E) as R. cbn [addLast] in R.
    eapply evstep_trans; [apply progress_evstep; exact R|].
    replace (3 * S j + n)%nat with (3 * j + (3 + n))%nat by lia. apply R'.
Qed.
Lemma wjumpX T (HT : T = tE \/ T = t1) : forall k w, w <> [] -> 0 <= Ew w - 4 * Z.of_nat k ->
  exists w' j, length w' = length w /\ Ew w' = Ew w - 4 * Z.of_nat k /\ ~ In pBp w' /\
    forall l n r, cfgR l n (regU U w) (tc T *> [S0]^^(4 * k) *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Proof.
  induction k as [|k IH]; intros w Hne H0.
  - destruct (wnormX T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w' & j & L & E & Hb & R).
    exists w', j. repeat split; try assumption; try lia.
  - destruct (wnormX T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w0 & j0 & L0 & E0 & Hb0 & R0).
    assert (Hne0 := ne_len w w0 Hne L0).
    destruct (rnd w0) as [[w1 c] e] eqn:E.
    destruct (rnd_law w0 w1 c e E) as (L1 & EE & [(-> & _ & EC) | (-> & EF & _)]).
    + assert (Ec := no_carry w0 w1 c true Hne0 ltac:(lia) E). subst c. cbn [b2z b2n] in *.
      destruct (IH w1 (ne_len w0 w1 Hne0 L1) ltac:(lia)) as (w' & j & L' & E' & Hb' & R').
      exists w', (j + 1 + j0)%nat. split; [lia|]. split; [lia|]. split; [exact Hb'|]. intros l n r.
      replace (4 * S k)%nat with (4 + 4 * k)%nat by lia. rewrite lpow_add, Str_app_assoc.
      pose proof (wround U w0 T l (3 * j0 + n) ([S0]^^(4 * k) *> r) HU HT w1 false true E) as R1. cbn [addLast] in R1.
      eapply evstep_trans; [apply R0|]. eapply evstep_trans; [apply progress_evstep; exact R1|].
      replace (3 * (j + 1 + j0) + n)%nat with (3 * j + (3 + (3 * j0 + n)))%nat by lia. apply R'.
    + exfalso. destruct (bfree_or_split w0) as [Hb | (u & v & -> & _)].
      * destruct (rndc_law w0 true w1 c false Hb E) as (_ & Hf & _). discriminate.
      * apply Hb0. apply in_or_app. right. left. reflexivity.
Qed.
Lemma jumpE T (HT : T = tE \/ T = t1) w G : w <> [] -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists X j, length X = length w /\ Ew X = Ew w - Z.of_N G + Z.of_N (G mod 4) /\ ~ In pBp X /\
    forall l n rr, cfgR l n (regU U w) (tc T *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
                   cfgR l (3 * j + n) (regU U X) (tc T *> [S0]^^(N.to_nat (G mod 4)) *> rr).
Proof.
  intros Hne H0. pose proof (N.div_mod G 4 ltac:(lia)) as ED. pose proof (N.mod_lt G 4 ltac:(lia)) as HM.
  set (k := N.to_nat (G / 4)).
  assert (EG : N.to_nat G = (4 * k + N.to_nat (G mod 4))%nat) by (unfold k; lia).
  destruct (wjumpX T HT k w Hne ltac:(unfold k; lia)) as (X & j & L & E & Hb & R).
  exists X, j. split; [exact L|]. split; [unfold k in E; lia|]. split; [exact Hb|]. intros l n rr.
  rewrite EG, lpow_add, Str_app_assoc. apply R.
Qed.
Lemma markE w G : w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists Z j, length Z = S (length w) /\ Ew Z = 4 * (Ew w - Z.of_N G) + 4 /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> rr) -[tm]->* cfgR l (3 * j + n) (regU U Z) (tc tE *> rr).
Proof.
  intros Hne Hb H0.
  destruct (jumpE tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & _ & R).
  exists (X ++ [pb (G mod 4)]), j. split; [rewrite length_app; cbn [length]; lia|].
  split; [rewrite (Ew_pb X _ Hb), E; lia|]. intros l n rr.
  pose proof (ident_m U X (G mod 4) l (3 * j + n) rr Hb) as EI. unfold rg in EI. unfold regU. rewrite <- EI. apply R.
Qed.
Fixpoint AnyE (I : Z) (G : N) (hs : list N) : Prop :=
  match hs with
  | [] => True
  | h :: hs' => (G mod 4 <= 2)%N /\ 0 <= I + Z.of_N (G mod 4) /\ AnyE (4 * I + 4 - Z.of_N h) h hs'
  end.
Fixpoint lastG (G : N) (hs : list N) : N := match hs with [] => G | h :: hs' => lastG h hs' end.
Theorem abs_anyE hs : forall w G, w <> [] -> AnyE (Ew w - Z.of_N G) G hs ->
  exists Zf j, length Zf = (length w + length hs)%nat /\ Ew Zf - Z.of_N (lastG G hs) = absI (Ew w - Z.of_N G) hs /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
                   cfgR l (3 * j + n) (regU U Zf) (tc tE *> [S0]^^(N.to_nat (lastG G hs)) *> rr).
Proof.
  induction hs as [|h hs IH]; intros w G Hne HA.
  - exists w, 0%nat. cbn [length absI lastG map trainR]. split; [lia|]. split; [reflexivity|intros; apply evstep_refl].
  - cbn [AnyE] in HA. destruct HA as (Hb & H0 & HA).
    destruct (markE w G Hne Hb ltac:(lia)) as (Z & j1 & LZ & EZ & RZ).
    assert (HZne : Z <> []) by (intro E0; subst Z; discriminate).
    assert (EI : Ew Z - Z.of_N h = 4 * (Ew w - Z.of_N G) + 4 - Z.of_N h) by lia.
    rewrite <- EI in HA.
    destruct (IH Z h HZne HA) as (Zf & j2 & LF & EF & RF).
    exists Zf, (j2 + j1)%nat. cbn [length absI lastG map trainR]. split; [lia|]. split; [rewrite EF, EI; reflexivity|].
    intros l n rr. eapply evstep_trans; [apply RZ|].
    replace (3 * (j2 + j1) + n)%nat with (3 * j2 + (3 * j1 + n))%nat by lia. apply RF.
Qed.
Theorem db_law w G (g : nat) : hok U = true -> w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  12 * Z.of_nat (length w + 2) <= 16 * (Ew w - Z.of_N G) + 16 -> (12 * (length w + 2) <= g)%nat ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + 2)%nat /\ Ew Z + Z.of_nat ck = 16 * (Ew w - Z.of_N G) + 16 /\
    (ck <= 12 * (length w + 2))%nat /\ (exists m, ck = 4 * m)%nat /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> Db *> [S0]^^g *> rr) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne Hb H0 HS Hg.
  destruct (jumpE tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & _ & R).
  set (W := X ++ [pb (G mod 4); pD]).
  assert (LW : length W = (length w + 2)%nat) by (unfold W; rewrite length_app; cbn [length]; lia).
  assert (EW : Ew W = 16 * (Ew w - Z.of_N G) + 16) by (unfold W; rewrite (Ew_pbD X _ Hb), E; lia).
  assert (HWne : W <> []) by (intro E0; rewrite E0 in LW; cbn in LW; lia).
  pose proof (fun l n r => norm_run false t1 U W l n r HH (or_intror eq_refl) HWne ltac:(rewrite LW, EW; exact HS)) as NR.
  cbv zeta in NR. set (k := tnorm (3 * length W) W) in *. set (Z := itw k W) in *. clearbody k Z.
  destruct (NR 0inf 0%nat 0inf) as (_ & A & B & C & D & F & F2 & _).
  exists Z, (k + j)%nat, (ckW W Z). split; [exact A|]. split; [exact B|]. split; [lia|]. split; [lia|]. split; [clear - F F2 LW; lia|].
  split.
  { destruct (Ew_mod4 W) as [m1 E1]. destruct (Ew_mod4 Z) as [m2 E2]. exists (Z.to_nat (m1 - m2)). unfold ckW in *. lia. }
  intros l n rr. eapply evstep_trans; [apply R|].
  pose proof (ident_b U X (G mod 4) l (3 * j + n) ([S0]^^g *> rr) Hb) as EI. unfold rg in EI. unfold regU. rewrite EI. fold W.
  replace g with (ckW W Z + (g - ckW W Z))%nat at 1 by lia. rewrite lpow_add, Str_app_assoc.
  destruct (NR l (3 * j + n)%nat ([S0]^^(g - ckW W Z) *> rr)) as (RN & _). cbn [rin tin] in RN.
  replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by lia. exact RN.
Qed.
End TE.
Lemma six_mod4 j : ((6 * lin3e0_fastphi.LpF j) mod 4 = 2)%N.
Proof.
  rewrite lin3e0_fastphi.LpF_eq. destruct j as [|j]; [reflexivity|]. rewrite LpN_S.
  replace (6 * (4 * LpN j + 1))%N with (2 + (6 * LpN j + 1) * 4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma AnyE_dts p : forall I G c, (G mod 4 = 2)%N -> 0 <= c -> 4 ^ Z.of_nat p + c <= I ->
  AnyE I G (dtsN p) /\ 1 + c <= absI I (dtsN p) /\ (lastG G (dtsN p) mod 4 = 2)%N.
Proof.
  induction p as [|p IH]; intros I G c HG Hc HI.
  - cbn [dtsN AnyE absI lastG]. change (4 ^ Z.of_nat 0) with 1 in HI. repeat split; [lia|exact HG].
  - cbn [dtsN AnyE absI lastG]. pose proof (six_LZ p) as E6. pose proof (p4pos p) as HP. rewrite p4S in HI.
    destruct (IH (4 * I + 4 - Z.of_N (6 * lin3e0_fastphi.LpF p)) (6 * lin3e0_fastphi.LpF p)%N c (six_mod4 p) Hc ltac:(lia)) as (A & B & C).
    split; [|split; [exact B|exact C]]. split; [lia|]. split; [lia|exact A].
Qed.
Theorem dead_law U w G p (g : nat) : hok U = true -> w <> [] -> (G mod 4 = 2)%N ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (length w + p + 2) <= Ew w - Z.of_N G -> (12 * (length w + p + 2) <= g)%nat ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + p + 2)%nat /\
    Ew Z + Z.of_nat ck = 16 * absI (Ew w - Z.of_N G) (dtsN p) + 16 /\
    (ck <= 12 * (length w + p + 2))%nat /\ (exists m, ck = 4 * m)%nat /\
    forall l n rr, cfgR l n (regP U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (dts p) (Db *> [S0]^^g *> rr)) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne HG HI Hg. pose proof (hok_le U HH) as HU.
  destruct (AnyE_dts p (Ew w - Z.of_N G) G (12 * Z.of_nat (length w + p + 2)) HG ltac:(lia) HI) as (HA & HB & HC).
  destruct (abs_anyE U HU (dtsN p) w G Hne HA) as (Zf & j1 & LF & EF & RF). rewrite dtsN_length in LF.
  assert (HZne : Zf <> []) by (intro E0; subst Zf; destruct w; [congruence|discriminate]).
  set (Gf := lastG G (dtsN p)) in *.
  destruct (db_law U HU Zf Gf g HH HZne ltac:(lia) ltac:(lia) ltac:(rewrite LF; lia) ltac:(rewrite LF; lia))
    as (Z & k & ck & A1 & A2 & A3 & A4 & A5 & A6 & R).
  exists Z, (k + j1)%nat, ck. rewrite LF in A3, A5. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [lia|].
  split; [exact A5|]. split; [exact A6|]. intros l n rr.
  rewrite <- dts_dtsN. eapply evstep_trans; [apply RF|].
  replace (3 * (k + j1) + n)%nat with (3 * k + (3 * j1 + n))%nat by lia. apply R.
Qed.
