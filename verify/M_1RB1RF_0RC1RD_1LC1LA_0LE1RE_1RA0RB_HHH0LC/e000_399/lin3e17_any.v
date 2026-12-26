From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_train lin3s7_blk lin3s7_cells lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_law.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition edg (x : ps) : Z :=
  match x with lin3k_phi.pA => 3 | pB => 2 | pBp => 1 | pC => 1 | pD => 0 | pDp => -1 end.
Fixpoint Ew (w : list ps) : Z :=
  match w with [] => 0 | x :: v => edg x * 4 ^ Z.of_nat (S (length v)) + Ew v end.
Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition b2n (b : bool) : N := if b then 1%N else 0%N.
Lemma p4S k : 4 ^ Z.of_nat (S k) = 4 * 4 ^ Z.of_nat k.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma p4pos k : 0 < 4 ^ Z.of_nat k.
Proof. apply Z.pow_pos_nonneg; lia. Qed.
Lemma Ew_app u v : Ew (u ++ v) = 4 ^ Z.of_nat (length v) * Ew u + Ew v.
Proof.
  induction u as [|x u IH]; [cbn [app Ew]; lia|]. cbn [app Ew]. rewrite IH, length_app.
  rewrite !p4S, Nat2Z.inj_add, Z.pow_add_r by lia. ring.
Qed.
Lemma Ew_ub w : Ew w <= 4 ^ Z.of_nat (S (length w)) - 4.
Proof.
  induction w as [|x v IH]; [cbn; lia|]. cbn [Ew length]. rewrite (p4S (S (length v))).
  pose proof (p4pos (S (length v))). destruct x; cbn [edg]; lia.
Qed.
Lemma Ew_Dp v : Ew (pDp :: v) < 0.
Proof. cbn [Ew edg]. pose proof (Ew_ub v). pose proof (p4pos (S (length v))). lia. Qed.
Theorem Ew_Ev w : Ev w = Ew w.
Proof.
  unfold Ev. induction w as [|x v IH]; [reflexivity|].
  cbn [Tv nfrz fex Ew]. rewrite <- IH.
  pose proof (pow4_Lp (length v)) as EL. apply (f_equal Z.of_N) in EL.
  rewrite N2Z.inj_pow, nat_N_Z in EL. change (Z.of_N 4) with 4 in EL.
  pose proof (LpN_pos (length v)) as HL.
  rewrite !N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 4) with 4.
  set (p := 4 ^ Z.of_nat (S (length v))) in *.
  destruct x; cbn [nfz tdg edg]; rewrite ?N2Z.inj_sub by lia; lia.
Qed.
Lemma rndc_law w : forall cin w' cout e, ~ In pBp w -> rndc cin w = (w', cout, e) ->
  length w' = length w /\ e = true /\
  Ew w' = Ew w - 4 * b2z cin + b2z cout * 4 ^ Z.of_nat (S (length w)) /\
  (nfrz w' + b2n cout <= nfrz w + b2n cin)%N /\ (cellsW w' + b2n cout = cellsW w + b2n cin)%N.
Proof.
  induction w as [|x v IH]; intros cin w' cout e Hb H.
  - cbn in H. injection H as <- <- <-. destruct cin; cbn; repeat split; lia.
  - assert (Hb' : ~ In pBp v) by (intro; apply Hb; right; assumption).
    assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    destruct (rndc cin v) as [[v2 c] e0] eqn:E.
    destruct (IH cin v2 c e0 Hb' E) as (L & Ee & EE & EF & EC).
    assert (H' : w' = (if c then pinc (pre x) else pre x) :: v2 /\ cout = cy x /\ e = e0).
    { destruct x; try congruence; cbn [rndc] in H; rewrite E in H; injection H as <- <- <-; auto. }
    destruct H' as (-> & -> & ->).
    cbn [length Ew nfrz cellsW]. rewrite L, EE. rewrite (p4S (S (length v))).
    set (p := 4 ^ Z.of_nat (S (length v))) in *.
    split; [reflexivity|]. split; [exact Ee|].
    destruct x; try congruence; destruct c; destruct cin; cbn [pre pinc cy edg b2z b2n nfz ccl] in *;
      (split; [lia|split; lia]).
Qed.
Theorem rnd_law w w' c e : rnd w = (w', c, e) ->
  length w' = length w /\ Ew w' = Ew w - 4 * b2z e + b2z c * 4 ^ Z.of_nat (S (length w)) /\
  ((e = true /\ ~ In pBp w /\ (cellsW w' + b2n c = cellsW w + 1)%N) \/
   (e = false /\ (nfrz w' + b2n c < nfrz w)%N /\ (cellsW w' + 3 + b2n c = cellsW w)%N)).
Proof.
  intro H. destruct (bfree_or_split w) as [Hb | (u & v & -> & Hu)].
  - destruct (rndc_law w true w' c e Hb H) as (L & -> & EE & EF & EC).
    split; [exact L|]. split; [cbn [b2z] in *; lia|]. left. cbn [b2n] in EC. auto.
  - unfold rnd in H. rewrite rndc_split in H by exact Hu.
    destruct (rndc false u) as [[u1 c1] e1] eqn:E. injection H as <- <- <-.
    destruct (rndc_law u false u1 c1 e1 Hu E) as (L & _ & EE & EF & EC).
    rewrite !length_app. cbn [length]. rewrite L. split; [reflexivity|].
    rewrite !Ew_app. cbn [Ew edg length b2z] in *. rewrite EE.
    split.
    + replace (S (length u + S (length v))) with (S (length u) + S (length v))%nat by lia.
      rewrite (Nat2Z.inj_add (S (length u))), Z.pow_add_r by lia. ring.
    + right. split; [reflexivity|]. rewrite !nfrz_app, !cellsW_app'. cbn [nfrz cellsW nfz ccl b2n] in *. lia.
Qed.
Lemma carry_top w w' e : rnd w = (w', true, e) -> w = [] \/ exists v, w = pDp :: v.
Proof.
  destruct w as [|x v]; [auto|]. intro H. right. unfold rnd in H.
  destruct x; cbn [rndc] in H; try (destruct (rndc true v) as [[v2 c] e0]);
    apply (f_equal (fun t => snd (fst t))) in H; cbn [fst snd cy] in H; try discriminate. eexists. reflexivity.
Qed.
Lemma no_carry w w' c e : w <> [] -> 0 <= Ew w -> rnd w = (w', c, e) -> c = false.
Proof.
  intros Hne H0 H. destruct c; [|reflexivity]. destruct (carry_top w w' e H) as [->|[v ->]]; [congruence|].
  pose proof (Ew_Dp v). lia.
Qed.
Section Any.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Definition regU (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0])%nat.
Lemma ne_len (w w' : list ps) : w <> [] -> length w' = length w -> w' <> [].
Proof. intros H L E. subst w'. destruct w; [congruence|discriminate]. Qed.
Lemma wnorm T (HT : T = tE \/ T = t1) l r : forall m w n, (N.to_nat (nfrz w) <= m)%nat -> w <> [] -> 0 <= Ew w ->
  exists w' n', length w' = length w /\ Ew w' = Ew w /\ ~ In pBp w' /\
    (N.of_nat n' + cellsW w' = N.of_nat n + cellsW w)%N /\
    cfgR l n (regU w) (tc T *> r) -[tm]->* cfgR l n' (regU w') (tc T *> r).
Proof.
  induction m as [|m IH]; intros w n Hm Hne H0; destruct (rnd w) as [[w1 c] e] eqn:E;
    destruct (rnd_law w w1 c e E) as (L & EE & [(-> & Hb & EC) | (-> & EF & EC)]);
    try (exists w, n; repeat split; try assumption; apply evstep_refl).
  - lia.
  - assert (Ec := no_carry w w1 c false Hne H0 E). subst c. cbn [b2z b2n] in *.
    pose proof (wround U w T l n r HU HT w1 false false E) as R. cbn [addLast] in R.
    destruct (IH w1 (3 + n)%nat ltac:(lia) (ne_len w w1 Hne L) ltac:(lia)) as (w' & n' & L' & E' & Hb' & Q' & R').
    exists w', n'. split; [lia|]. split; [lia|]. split; [exact Hb'|]. split; [lia|].
    eapply evstep_trans; [apply progress_evstep; exact R|]. exact R'.
Qed.
Lemma wjumpN T (HT : T = tE \/ T = t1) l r : forall k w n, w <> [] -> 0 <= Ew w - 4 * Z.of_nat k ->
  exists w' n', length w' = length w /\ Ew w' = Ew w - 4 * Z.of_nat k /\ ~ In pBp w' /\
    (N.of_nat n' + cellsW w' = N.of_nat n + cellsW w + 4 * N.of_nat k)%N /\
    cfgR l n (regU w) (tc T *> [S0]^^(4 * k) *> r) -[tm]->* cfgR l n' (regU w') (tc T *> r).
Proof.
  induction k as [|k IH]; intros w n Hne H0.
  - destruct (wnorm T HT l r (N.to_nat (nfrz w)) w n (le_n _) Hne ltac:(lia)) as (w' & n' & L & E & Hb & Q & R).
    exists w', n'. repeat split; try assumption; lia.
  - replace (4 * S k)%nat with (4 + 4 * k)%nat by lia. rewrite lpow_add, Str_app_assoc.
    destruct (wnorm T HT l ([S0]^^4 *> [S0]^^(4 * k) *> r) (N.to_nat (nfrz w)) w n (le_n _) Hne ltac:(lia))
      as (w0 & n0 & L0 & E0 & Hb0 & Q0 & R0).
    assert (Hne0 := ne_len w w0 Hne L0).
    destruct (rnd w0) as [[w1 c] e] eqn:E.
    destruct (rnd_law w0 w1 c e E) as (L1 & EE & [(-> & _ & EC) | (-> & EF & _)]).
    + assert (Ec := no_carry w0 w1 c true Hne0 ltac:(lia) E). subst c. cbn [b2z b2n] in *.
      pose proof (wround U w0 T l n0 ([S0]^^(4 * k) *> r) HU HT w1 false true E) as R1. cbn [addLast] in R1.
      destruct (IH w1 (3 + n0)%nat (ne_len w0 w1 Hne0 L1) ltac:(lia)) as (w' & n' & L' & E' & Hb' & Q' & R').
      exists w', n'. split; [lia|]. split; [lia|]. split; [exact Hb'|]. split; [lia|].
      eapply evstep_trans; [exact R0|]. eapply evstep_trans; [apply progress_evstep; exact R1|]. exact R'.
    + exfalso. destruct (bfree_or_split w0) as [Hb | (u & v & -> & _)].
      * destruct (rndc_law w0 true w1 c false Hb E) as (_ & Hf & _). discriminate.
      * apply Hb0. apply in_or_app. right. left. reflexivity.
Qed.
Lemma wcont_any X (h : nat) l n rr : X <> [] -> ~ In pBp X -> 0 <= Ew X -> (4 <= h)%nat ->
  exists Z, length Z = S (length X) /\ Ew Z = 4 * Ew X - 8 /\ (cellsW Z = cellsW X + 3)%N /\
    cfgR l n (regU X) (tc t1 *> [S0]^^2 *> mk6 *> [S0]^^h *> rr) -[tm]->+
    cfgR l (3 + n) (regU Z) (tc t1 *> [S0]^^(h - 4) *> rr).
Proof.
  intros Hne Hb H0 Hh. destruct (rnd (X ++ [pDp])) as [[Z c] e] eqn:E.
  assert (Ec : c = false).
  { destruct c; [|reflexivity]. destruct (carry_top _ _ _ E) as [E0|[v E0]].
    - destruct X; discriminate.
    - destruct X as [|x X]; [congruence|]. cbn [app] in E0. injection E0 as -> _. pose proof (Ew_Dp X). lia. }
  subst c.
  destruct (rnd_law _ _ _ _ E) as (L & EE & [(-> & _ & EC) | (-> & _ & _)]).
  - exists Z. rewrite length_app in L. cbn [length] in L. split; [lia|].
    rewrite Ew_app in EE. cbn [Ew edg length b2z] in EE. change (4 ^ Z.of_nat 1) with 4 in EE.
    split; [lia|]. rewrite cellsW_app' in EC. cbn [cellsW ccl b2n] in EC. split; [lia|].
    replace h with (4 + (h - 4))%nat at 1 by lia. rewrite lpow_add, Str_app_assoc.
    pose proof (wcontact U X l n ([S0]^^(h - 4) *> rr) HU Hb Z false true E) as R. cbn [addLast] in R. exact R.
  - exfalso. destruct (rndc_law _ true Z false false (noBp_snoc X Hb) E) as (_ & Hf & _). discriminate.
Qed.
Theorem mark_any w k (h : nat) l n rr : w <> [] -> 0 <= Ew w - 4 * Z.of_nat k -> (4 <= h)%nat ->
  exists Z n', length Z = S (length w) /\ Ew Z = 4 * (Ew w - 4 * Z.of_nat k) - 8 /\
    (N.of_nat n' + cellsW Z = N.of_nat n + cellsW w + (4 * N.of_nat k + 2) + 4)%N /\
    cfgR l n (regU w) (tc t1 *> [S0]^^(4 * k + 2) *> mk6 *> [S0]^^h *> rr) -[tm]->+
    cfgR l n' (regU Z) (tc t1 *> [S0]^^(h - 4) *> rr).
Proof.
  intros Hne H0 Hh. rewrite lpow_add, Str_app_assoc.
  destruct (wjumpN t1 (or_intror eq_refl) l ([S0]^^2 *> mk6 *> [S0]^^h *> rr) k w n Hne H0)
    as (X & n1 & L & E & Hb & Q & R).
  destruct (wcont_any X h l n1 rr (ne_len w X Hne L) Hb ltac:(lia) Hh) as (Z & LZ & EZ & CZ & RZ).
  exists Z, (3 + n1)%nat. split; [lia|]. split; [lia|]. split; [lia|].
  eapply evstep_progress_trans; [exact R|]. exact RZ.
Qed.
Fixpoint AnyOK (T : Z) (G : N) (hs : list N) : Prop :=
  match hs with
  | [] => True
  | h :: hs' => (G mod 4 = 2)%N /\ (4 <= h)%N /\ 0 <= T - Z.of_N (G - 2) /\
                AnyOK (4 * (T - Z.of_N (G - 2)) - 8) (h - 4) hs'
  end.
Theorem abs_any hs : forall w G l n rr, w <> [] -> AnyOK (Ew w) G hs ->
  exists Zf n', length Zf = (length w + length hs)%nat /\ Ew Zf = absT (Ew w) G hs /\
    (N.of_nat n' + cellsW Zf = N.of_nat n + cellsW w + absQ G hs)%N /\
    cfgR l n (regU w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
    cfgR l n' (regU Zf) (tc t1 *> [S0]^^(N.to_nat (absG G hs)) *> rr).
Proof.
  induction hs as [|h hs IH]; intros w G l n rr Hne HA.
  - exists w, n. cbn [length absT absQ absG map trainR]. repeat split; try lia. apply evstep_refl.
  - cbn [AnyOK] in HA. destruct HA as (Hm & Hh & H0 & HA).
    pose proof (N.div_mod G 4 ltac:(lia)) as ED. rewrite Hm in ED.
    set (k := N.to_nat (G / 4)).
    assert (EG : N.to_nat G = (4 * k + 2)%nat) by (unfold k; lia).
    assert (EG2 : Z.of_N (G - 2) = 4 * Z.of_nat k) by (unfold k; lia).
    rewrite EG2 in H0, HA.
    destruct (mark_any w k (N.to_nat h) l n (trainR (map N.to_nat hs) rr) Hne H0 ltac:(lia))
      as (Z & n1 & LZ & EZ & QZ & RZ).
    rewrite <- EZ in HA.
    assert (HZne : Z <> []) by (intro E0; subst Z; discriminate).
    destruct (IH Z (h - 4)%N l n1 rr HZne HA) as (Zf & n2 & LF & EF & QF & RF).
    exists Zf, n2. cbn [length absT absQ absG map trainR]. rewrite EG2.
    split; [lia|]. split; [rewrite EF, EZ; reflexivity|]. split; [lia|].
    rewrite EG. eapply evstep_trans; [apply progress_evstep; exact RZ|].
    replace (N.to_nat h - 4)%nat with (N.to_nat (h - 4)) by lia. exact RF.
Qed.
End Any.
