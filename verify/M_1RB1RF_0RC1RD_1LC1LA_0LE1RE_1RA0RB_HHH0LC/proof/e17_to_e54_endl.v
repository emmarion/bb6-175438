(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e1b_to_e1b_sim8 e9_to_e16_pi
 m3_to_s6_dd r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e17_any.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_train lin3s7_blk lin3s7_cells lin3e9_unit lin3e15_psi lin3e17_word
 lin3e17_abs lin3e17_law.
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
      (split; [(clear - p;lia)|split; (clear - EC EF;lia)]).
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
      destruct (IH w1 (3 + n0)%nat (ne_len w0 w1 Hne0 L1) ltac:(clear - E0 EE H0;lia)) as (w' & n' & L' & E' & Hb' & Q' & R').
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
    assert (EG2 : Z.of_N (G - 2) = 4 * Z.of_nat k) by (unfold k; (clear - ED Hm k;lia)).
    rewrite EG2 in H0, HA.
    destruct (mark_any w k (N.to_nat h) l n (trainR (map N.to_nat hs) rr) Hne H0 ltac:(lia))
      as (Z & n1 & LZ & EZ & QZ & RZ).
    rewrite <- EZ in HA.
    assert (HZne : Z <> []) by (intro E0; subst Z; discriminate).
    destruct (IH Z (h - 4)%N l n1 rr HZne HA) as (Zf & n2 & LF & EF & QF & RF).
    exists Zf, n2. cbn [length absT absQ absG map trainR]. rewrite EG2.
    split; [(clear - ED EG2 Hm LF LZ k;lia)|]. split; [rewrite EF, EZ; reflexivity|]. split; [(clear - EG EG2 Hm QF QZ k;lia)|].
    rewrite EG. eapply evstep_trans; [apply progress_evstep; exact RZ|].
    replace (N.to_nat h - 4)%nat with (N.to_nat (h - 4)) by lia. exact RF.
Qed.
End Any.
End lin3e17_any.

Module lin3e48_abse.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3r13_psi lin3e15_psi lin3e15_cross lin3e17_abs.
Local Open Scope N_scope.
Definition regE (w : list ps) : list rt := enc ((2 :: []) ++ dg w ++ [0])%nat.
Lemma regE_phi P w : okG w -> length w = P ->
  enc (fst (phiFN (FE P t1) (idx w))) = regE w /\ snd (phiFN (FE P t1) (idx w)) = t1.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  split; [|reflexivity]. cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb. reflexivity.
Qed.
Lemma psiE_G P w : okG w -> length w = P -> psi (FE P t1) (idx w) = (Ev w - Z.of_N (baseF (FE P t1)) + 2 * Z.of_nat P)%Z.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  pose proof (psi_fam_G (FE P t1) (idx w) (or_intror eq_refl)) as E. cbn [maxSN levF] in E.
  unfold rrF, offF, hdF, rrF in E. cbn [isOdd] in E. rewrite Hb in E. specialize (E ltac:(lia) Hlt). rewrite E. lia.
Qed.
Definition okI (w : list ps) : bool := match okGS w with Some (l, sl) => sl + 2 <=? l | None => false end.
Lemma okI_ok w : okI w = true -> okG w /\ 1 <= idx w.
Proof.
  unfold okI. destruct (okGS w) as [[l sl]|] eqn:E; [|discriminate]. intro H. apply N.leb_le in H.
  destruct (okGS_ok w l sl E) as (A & _ & _ & B). split; [exact A|lia].
Qed.
Definition candX (P : nat) (T : Z) : option (list ps) :=
  let W := lowU P (Z.to_N T / 4) [] in
  if (tchk P T && okI W)%bool then Some W else
  let W4 := lowU P (Z.to_N (T + 4) / 4) [] in
  let X := removelast W4 ++ [pDp] in
  if (Nat.leb 1 P && tchk P (T + 4) && isDb (lastP W4) && okI X)%bool then Some X else None.
Fixpoint normG (fuel : nat) (Z : list ps) (j k : N) : option (list ps * N * N) :=
  if okI Z then Some (Z, j, k) else
  match fuel with
  | O => None
  | S f => match rnd Z with (Z', false, e) => normG f Z' (j + 1) (if e then k + 1 else k) | _ => None end
  end.
Lemma normG_val fuel : forall Z j k Zf j' k', normG fuel Z j k = Some (Zf, j', k') ->
  okG Zf /\ 1 <= idx Zf /\ length Zf = length Z /\ Ev Zf = (Ev Z - 4 * Z.of_N (k' - k))%Z /\ k <= k' /\ j <= j'.
Proof.
  induction fuel as [|f IH]; intros Z j k Zf j' k' H; cbn [normG] in H; destruct (okI Z) eqn:K;
    try (injection H as <- <- <-; destruct (okI_ok _ K); repeat split; try assumption; try lia;
         replace (k - k) with 0 by lia; lia); try discriminate.
  destruct (rnd Z) as [[Z' c] e] eqn:E. destruct c; [discriminate|].
  destruct (lin3e17_any.rnd_law _ _ _ _ E) as (L & EE & _). rewrite <- !lin3e17_any.Ew_Ev in EE. cbn [lin3e17_any.b2z] in EE.
  destruct (IH _ _ _ _ _ _ H) as (A & B & C & D & F & G).
  split; [exact A|]. split; [exact B|]. split; [lia|]. destruct e; cbn [lin3e17_any.b2z] in EE; (split; [lia|split; lia]).
Qed.
Fixpoint absI (I : Z) (hs : list N) : Z := match hs with [] => I | h :: hs' => absI (4 * I + 4 - Z.of_N h) hs' end.
Fixpoint sumN (hs : list N) : N := match hs with [] => 0 | h :: hs' => h + sumN hs' end.
End lin3e48_abse.

Module lin3e49_te.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e17_word lin3e48_abse.
Local Open Scope N_scope.
Definition pb (b : N) : ps := if b =? 0 then pC else if b =? 1 then pD else pDp.
Lemma pb_cases b : b <= 2 -> (b = 0 /\ pb b = pC) \/ (b = 1 /\ pb b = pD) \/ (b = 2 /\ pb b = pDp).
Proof.
  intro H. destruct (N.eq_dec b 0) as [->|]; [left; auto|]. destruct (N.eq_dec b 1) as [->|]; [right; left; auto|].
  right; right. assert (b = 2) by lia. subst. auto.
Qed.
Lemma cells_pb X b : b <= 2 -> cellsW (X ++ [pb b]) = cellsW X + b.
Proof. intro H. rewrite cellsW_app'. destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia. Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Definition rg (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0])%nat.
Fixpoint rndG (fuel : nat) (w : list ps) (g j : N) : option (list ps * N * N) :=
  if g <? 4 then Some (w, g, j) else
  match fuel with
  | O => None
  | S f => match rnd w with (w', false, e) => rndG f w' (if e then g - 4 else g) (j + 1) | _ => None end
  end.
Lemma normG_runT fuel : forall Z j k Zf j' k' l n r, normG fuel Z j k = Some (Zf, j', k') ->
  cfgR l n (rg Z) (tc tE *> [S0]^^(4 * N.to_nat (k' - k)) *> r) -[tm]->*
  cfgR l (3 * N.to_nat (j' - j) + n) (rg Zf) (tc tE *> r).
Proof.
  induction fuel as [|f IH]; intros Z j k Zf j' k' l n r H; cbn [normG] in H; destruct (okI Z) eqn:K;
    try (injection H as <- <- <-; replace (k - k) with 0 by lia; replace (j - j) with 0 by lia; apply evstep_refl); try discriminate.
  destruct (rnd Z) as [[Z' c] e] eqn:E. destruct c; [discriminate|].
  destruct (normG_val _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Hk & Hj).
  pose proof (IH _ _ _ _ _ _ l (3 + n)%nat r H) as R2.
  destruct e.
  - replace (4 * N.to_nat (k' - k))%nat with (4 + 4 * N.to_nat (k' - (k + 1)))%nat by lia. rewrite lpow_add, Str_app_assoc.
    pose proof (wround U Z tE l n ([S0]^^(4 * N.to_nat (k' - (k + 1))) *> r) HU (or_introl eq_refl) _ _ _ E) as R1.
    rewrite addLast_false in R1.
    eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (3 * N.to_nat (j' - j) + n)%nat with (3 * N.to_nat (j' - (j + 1)) + (3 + n))%nat by lia. exact R2.
  - pose proof (wround U Z tE l n ([S0]^^(4 * N.to_nat (k' - k)) *> r) HU (or_introl eq_refl) _ _ _ E) as R1.
    rewrite addLast_false in R1.
    eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (3 * N.to_nat (j' - j) + n)%nat with (3 * N.to_nat (j' - (j + 1)) + (3 + n))%nat by lia. exact R2.
Qed.
Definition SMALL : N := 256.
Definition adv (P : nat) (Tw : Z) (w : list ps) (G : N) : option (list ps * N) :=
  if G <? SMALL then
    match rndG 200 w G 0 with Some (X, b, _) => Some (X, b) | None => None end
  else
    match normG 6 w 0 0 with
    | Some (Z, _, k) =>
      let G' := G - 4 * k in
      let b := G' mod 4 in
      match candX P (Tw - Z.of_N (4 * k) - Z.of_N (G' - b)) with Some X => Some (X, b) | None => None end
    | None => None
    end.
Lemma ident_m w b l n r : b <= 2 ->
  cfgR l n (rg w) (tc tE *> [S0]^^(N.to_nat b) *> mk6 *> r) = cfgR l n (rg (w ++ [pb b])) (tc tE *> r).
Proof.
  intro H. rewrite (mark_ident (rg w) tE (N.to_nat b) (dgt (N.to_nat b) ++ [T0]) tE l n r eq_refl). f_equal.
  unfold rg. rewrite dg_app, !enc_app.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; rewrite <- ?app_assoc; reflexivity.
Qed.
End TE.
Lemma regET_phi P w : okG w -> length w = P -> enc (fst (phiFN (FE P tE) (idx w))) = rg [] w.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb. reflexivity.
Qed.
End lin3e49_te.

Module lin3e50_btrain.
Import lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3s7_blk lin3e15_psi lin3e49_te.
Local Open Scope N_scope.
Definition Db : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Lemma cells_pbD X b : b <= 2 -> cellsW (X ++ [pb b; pD]) = cellsW X + b + 1.
Proof. intro H. rewrite cellsW_app'. destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia. Qed.
Section BT.
Variable U : list nat.
Lemma ident_b w b l n r : b <= 2 ->
  cfgR l n (rg U w) (tc tE *> [S0]^^(N.to_nat b) *> Db *> r) = cfgR l n (rg U (w ++ [pb b; pD])) (tc t1 *> r).
Proof.
  intro H.
  change (Db *> r) with (mk6 *> [S0]^^(N.to_nat 1) *> mk6 *> tc t1 *> r).
  rewrite (ident_m U w b l n _ H).
  rewrite (ident_m U (w ++ [pb b]) 1 l n (tc t1 *> r) ltac:(lia)).
  rewrite <- app_assoc. reflexivity.
Qed.
End BT.
End lin3e50_btrain.

Module lin3e51_blife.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s3_fdesc lin3r6_desc lin3d26_debris.
Lemma c_contact7 : forall l r, l {{B}}> [0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_death1 : forall l r,
  l <* <[1;1;0;0] {{C}}> [1;0; 0;0;1;1;1; 1;1;1; 1;1;1; 1;1;1; 1;1;1] *> [0]^^36 *> r -[tm]->*
  l <* [1]^^32 <* <[0;1;1;0] <* [1]^^8 <* <[0;1;1;0;1;1;1;0] {{C}}> [1;0;0;1;1;1;1] *> r.
Proof. intros l r. cbn [lpow]. es' & l r. Qed.
Lemma contact7 l K Y r :
  CBr l K [] ([S0] *> [S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (3%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_contact7 (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
Local Open Scope nat_scope.
Fixpoint dstk (q : nat) : list nat := match q with O => [3; 2; 8] | S q' => dstk q' ++ [2; gtok (S q')] end.
Lemma death1 l0 r : cfgR l0 2 (enc (phiO 1 8)) (tc tE *> [S0]^^36 *> r) -[tm]->* CHr l0 (dstk 1) [T1] ([S1] *> r).
Proof. exact (c_death1 l0 r). Qed.
Definition clO (q s : nat) : nat := rl (enc (phiO q s)).
Lemma dsum_dg_le w : dsum (dg w) <= 3 * length w.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [dg length]. rewrite lin3d14_kappa.dsum_app. destruct x; cbn [pdig dsum]; lia. Qed.
Lemma clO_le q s : clO q s <= 9 * q + 13.
Proof.
  unfold clO, phiO. pose proof (dsum_dg_le (blk q (Lp q - 1))) as A. pose proof (dsum_dg_le (blk q (s - 1))) as B0.
  pose proof (dsum_dg_le (blk q (s - Lp q - 1))) as C. rewrite !blk_len in *.
  destruct (s =? 0); [|destruct (s <=? Lp q)]; rewrite rl_enc; cbn [dsum length];
    rewrite ?lin3d14_kappa.dsum_app, ?length_app, ?lin3d14_kappa.dg_len', ?blk_len; cbn [dsum length]; lia.
Qed.
Lemma Lp_ge q : q + 1 <= Lp q.
Proof. induction q as [|q IH]; cbn [Lp]; lia. Qed.
Lemma level_cost q c : 2 <= q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) tE = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), tE, c) ->
  usedF (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) + usedEnd (FO q tE) + c + clO q (2 * Lp q - 2) =
  6 * Lp q + 6 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros Hq HR. pose proof (Lp_pos q) as HL.
  assert (HF : famOK (FO q tE)) by (left; reflexivity).
  pose proof (usedF_eq (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd tlen tc length] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q tE)) as C2. cbn [tlen tc length] in C2.
  assert (UE : usedEnd (FO q tE) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd tlen tc length]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1. cbn [tlen tc length] in C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Theorem Bdesc q : 1 <= q -> forall l0 D g r, D + clO q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 9 ->
  cfgR l0 2 (enc (phiO q (2 * Lp q - 2))) (tc tE *> [S0]^^(D + g) *> r) -[tm]->* CHr l0 (dstk q) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  induction q as [|q IH]; intros Hq l0 D g r HD; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0].
  - assert (D = 36) by (cbn in HD; lia). subst D.
    rewrite zeros_add. exact (death1 l0 ([S0]^^g *> r)).
  - assert (Hq1 : 1 <= q) by lia. pose proof (Lp_ge q) as HG.
    destruct (conjO q (2 * Lp q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
    replace (2 * Lp q - 1 - 1) with (2 * Lp q - 2) in Hc by lia.
    pose proof (level_cost (S q) c ltac:(lia)) as LC. replace (S q - 1) with q in LC by lia. specialize (LC Hc).
    pose proof (clO_le q (2 * Lp q - 2)) as BD.
    set (b := usedF (FO (S q) tE) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) + usedEnd (FO (S q) tE) + c) in *.
    set (D' := 8 * Lp q + 4 * q + 9 - clO q (2 * Lp q - 2)).
    assert (ED : D = b + D') by (unfold D'; cbn [Lp] in *; lia).
    destruct (fstep (S q) tE (2 * Lp (S q) - 2) 2 (D + g) l0 r _ _ c (or_introl eq_refl) ltac:(lia) ltac:(lia)
                ltac:(replace (S q - 1) with q by lia; exact Hc) ltac:(fold b; lia)) as (_ & _ & R1).
    fold b in R1. replace (S q - 1) with q in R1 by lia.
    eapply evstep_trans; [exact R1|].
    replace (D + g - b) with (D' + g) by lia.
    pose proof (IH Hq1 (ls l0 [2; 6 + 3 * (2 * Lp (S q) - 2) + 2]) D' g r ltac:(unfold D'; lia)) as R2.
    eapply evstep_trans; [exact R2|].
    cbn [dstk]. unfold CHr. rewrite ls_app'.
    replace (6 + 3 * (2 * Lp (S q) - 2) + 2) with (gtok (S q)) by (unfold gtok; pose proof (Lp_pos (S q)); lia).
    apply evstep_refl.
Qed.
Theorem Blife p Y : 1 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) ->
  forall l K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr l K [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr l (dstk p ++ 3 :: K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l K N g r HN. pose proof (Lp_pos p) as HL.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HG. unfold clO in BD.
  set (D := N - c).
  assert (EN : N = c + D) by (unfold D; lia).
  eapply evstep_trans; [apply contact7|].
  rewrite EN, <- Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls l (3 :: K)) 2) Y tE _ tE c ([S0]^^(D + g) *> r) Hc)|].
  eapply evstep_trans; [exact (Bdesc p Hp (ls l (3 :: K)) D g r ltac:(unfold clO, D; lia))|].
  unfold CHr. rewrite ls_app'. apply evstep_refl.
Qed.
End lin3e51_blife.

Module lin3e51_wake.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3r6_desc lin3c2_coll lin3e50_btrain lin3e51_blife.
Local Open Scope nat_scope.
Fixpoint wtl (q : nat) : list rt :=
  match q with O => repeat Tp 5 ++ [T1; T0; T1; T0] | S q' => repeat Tp (6 * Lp (S q') - 1) ++ T1 :: T0 :: wtl q' end.
Fixpoint dts (q : nat) : list nat := match q with O => [] | S q' => 6 * Lp q' :: dts q' end.
Lemma walk_dstk q : walk (dstk q) [T1] = Some (Tp :: wtl q).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [dstk]. rewrite walk_app, IH. pose proof (Lp_pos (S q)) as HL.
  assert (G2 : 2 <= gtok (S q)) by (unfold gtok; lia).
  cbn [walk nz andb]. replace (2 <=? gtok (S q)) with true by (symmetry; apply Nat.leb_le; exact G2).
  cbn [Nat.leb andb]. unfold wstep. cbn [Nat.sub repeat app tl0 nz wtl].
  replace (gtok (S q) - 2) with (S (6 * Lp (S q) - 1)) by (unfold gtok; lia). reflexivity.
Qed.
Lemma zeros_S k (x : side) : [S0]^^k *> S0 >> x = [S0]^^(S k) *> x.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [lpow Str_app app] in *. rewrite IH. reflexivity. Qed.
Lemma rs_wtl q r : rs (wtl q) ([S1] *> r) = [S0]^^(6 * Lp q) *> trainR (dts q) (Db *> r).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [wtl dts trainR]. rewrite rs_repP. cbn [rs rc]. rewrite IH. pose proof (Lp_pos (S q)) as HL.
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp q) *> trainR (dts q) (Db *> r))
    with (S0 >> mk6 *> [S0]^^(6 * Lp q) *> trainR (dts q) (Db *> r)).
  rewrite zeros_S. replace (S (6 * Lp (S q) - 1)) with (6 * Lp (S q)) by lia. reflexivity.
Qed.
Section WK.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Definition rgw (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0]).
Lemma sweep_word X w1 c1 e1 l n r : ~ In pBp X -> rndc false X = (w1, c1, e1) ->
  cfgR l n (rgw X) r -[tm]->+ CBr (base l (3 + n)) (stk ((addLast c1 (1 :: U) ++ dg w1) ++ [0])) [] r.
Proof.
  intros Hb E. unfold rgw.
  change (enc ((2 :: U) ++ dg X ++ [0])) with (Tp :: T1 :: enc (U ++ dg X ++ [0])).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  apply sweepE_end. rewrite !enc_app. change [3] with (stk [1]). rewrite sw01 by exact HU. cbn [app].
  rewrite (sw_pairs X (1 :: U) _) by (discriminate || exact Hb). rewrite E.
  cbn [enc dt app sweepE]. rewrite stk_snoc. reflexivity.
Qed.
Section Life.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Variables (N g : nat).
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12.
Lemma life_walk D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S0] *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [1]))) ([S0]^^(6 * Lp p) *> trainR (dts p) (Db *> [S0]^^g *> r)).
Proof.
  intro HD.
  eapply evstep_trans; [exact (Blife p Y Hp EY (base l m) (stk D) N g r HN)|].
  assert (HW : walk (dstk p ++ 3 :: stk D) [T1] = Some (enc (inc_head (D ++ [1])) ++ wtl p)).
  { rewrite walk_app, walk_dstk. change (3 :: stk D) with ((1 + 2) :: stk D). rewrite <- stk_snoc.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_wtl. apply evstep_refl.
Qed.
End Life.
End WK.
End lin3e51_wake.

Module lin3e51_wakef.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wake.
Local Open Scope N_scope.
Definition fzr (p : nat) : list rt := tl (tl (enc (fst (phiFN (FO p tE) (2 * LpN p - 1))))).
Definition fzB (p : nat) (r : side) : side := [S1]^^7 *> rs (T1 :: fzr p) r.
Definition fzcl (p : nat) : nat := rl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3e0_fastphi.LpF p - 1)))).
Lemma fzr_eq p : (Tp :: T1 :: fzr p) = enc (phiO p (2 * Lp p - 1)).
Proof.
  unfold fzr.
  replace (2 * LpN p - 1) with (N.of_nat (2 * Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite phiFN_eq. cbn [phiF fst]. unfold phiO.
  destruct (2 * Lp p - 1 =? 0)%nat; [reflexivity|]. destruct (2 * Lp p - 1 <=? Lp p)%nat; reflexivity.
Qed.
Lemma fzcl_eq p : fzcl p = rl (Tp :: T1 :: fzr p).
Proof.
  unfold fzcl. rewrite lin3e1b_fastphi2.phiFNW2_eq, lin3e0_fastphi.LpF_eq, fzr_eq.
  replace (2 * LpN p - 1) with (N.of_nat (2 * Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite phiFN_eq. reflexivity.
Qed.
Lemma dts_dtsN p : map N.to_nat (dtsN p) = dts p.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [dtsN dts map]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq. f_equal. lia.
Qed.
Definition bneed (p : nat) : N := 8 * lin3e0_fastphi.LpF p + 1 - 3 * N.of_nat p.
Definition bchk (p : nat) (g2 : N) : bool := (Nat.leb 1 p && Nat.eqb (fzcl p) (7 * p + 11) && (bneed p <=? g2))%bool.
Lemma bchk_ok p g2 : bchk p g2 = true ->
  (1 <= p)%nat /\ bneed p <= g2 /\ bneed p + 3 * N.of_nat p = 8 * LpN p + 1 /\
  (N.to_nat (bneed p) + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12)%nat.
Proof.
  unfold bchk. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.eqb_eq in H2. apply N.leb_le in H3.
  rewrite fzcl_eq in H2. unfold bneed in *. rewrite lin3e0_fastphi.LpF_eq in *. rewrite LpN_eq in *.
  pose proof (Lp_ge p). repeat split; lia.
Qed.
End lin3e51_wakef.

Module lin3e88_norm.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3e15_psi lin3e15_cross lin3e17_any lin3e48_abse.
Definition rw (w : list ps) : list ps := fst (fst (rnd w)).
Fixpoint itw (n : nat) (w : list ps) : list ps := match n with O => w | S k => itw k (rw w) end.
Lemma okGS_complete w : okG w -> exists l sl, okGS w = Some (l, sl).
Proof.
  induction w as [|x v IH]; intro H; [exists 1%N, 0%N; reflexivity|].
  cbn [okG] in H. destruct H as [Hv Hx]. destruct (IH Hv) as (l0 & s0 & E).
  destruct (okGS_ok v l0 s0 E) as (_ & _ & El & Es). cbn [okGS]. rewrite E. unfold okG1.
  destruct x.
  - destruct (N.leb_spec 1 s0); [eauto|lia].
  - eauto.
  - destruct (N.eqb_spec s0 0); [eauto|lia].
  - eauto.
  - eauto.
  - destruct (N.eqb_spec s0 0); [eauto|lia].
Qed.
Lemma okI_complete w : okG w -> (1 <= idx w)%N -> okI w = true.
Proof.
  intros H H1. destruct (okGS_complete w H) as (l & sl & E). unfold okI. rewrite E.
  destruct (okGS_ok w l sl E) as (_ & _ & _ & Es). apply N.leb_le. lia.
Qed.
Lemma rnd_okG v : okG v -> exists e,
  rnd v = (blkN (length v) (if (idx v =? 0)%N then LpN (length v) - 1 else idx v - 1)%N, (idx v =? 0)%N, e).
Proof.
  intro Hv. destruct (okG_blk v Hv) as (Hf & Hlt & Hb).
  set (p := length v) in *. set (rho := N.to_nat (idx v)).
  assert (Hr : rho < Lp p) by (unfold rho; rewrite LpN_eq in Hlt; lia).
  destruct (rnd_blk p rho Hr) as [e E]. exists e.
  rewrite <- (N2Nat.id (idx v)) in Hb. fold rho in Hb. rewrite blkN_eq in Hb. rewrite Hb in E. rewrite E.
  unfold predw.
  destruct (Nat.eqb_spec rho 0) as [E0|E0]; destruct (N.eqb_spec (idx v) 0) as [E1|E1]; try (unfold rho in *; lia).
  - rewrite <- blkN_eq. repeat f_equal. rewrite LpN_eq. lia.
  - rewrite <- blkN_eq. repeat f_equal. unfold rho. lia.
Qed.
Theorem okG_rnd1 x v : okG v -> okG (rw (x :: v)).
Proof.
  intro Hv. unfold rw. destruct (ps_eq_dec x pBp) as [->|Hx].
  { cbn. split; [exact Hv|exact I]. }
  rewrite (rnd_cons x v Hx). cbn [fst]. destruct (rnd_okG v Hv) as [e E]. rewrite E. cbn [fst snd].
  destruct (okG_blk v Hv) as (Hf & Hlt & Hb).
  set (r' := (if (idx v =? 0)%N then (LpN (length v) - 1)%N else (idx v - 1)%N)).
  assert (Hr' : (r' < LpN (length v))%N) by (unfold r'; destruct (N.eqb_spec (idx v) 0); lia).
  cbn [okG]. split; [apply blk_okG; exact Hr'|]. rewrite blkN_length, (idx_blkN _ _ Hr').
  unfold r'. destruct (N.eqb_spec (idx v) 0); destruct x; cbn [pre pinc]; try congruence; try exact I; lia.
Qed.
Lemma rw_length w : length (rw w) = length w.
Proof. unfold rw, rnd. apply lin3c1_entry.rndc_len. Qed.
Lemma itw_length n : forall w, length (itw n w) = length w.
Proof. induction n as [|n IH]; intro w; [reflexivity|]. cbn [itw]. rewrite IH. apply rw_length. Qed.
Theorem okG_rw w : okG w -> okG (rw w).
Proof. destruct w as [|x v]; [intros _; exact I|]. cbn [okG]. intros [Hv _]. apply okG_rnd1. exact Hv. Qed.
Lemma okG_itw n : forall w, okG w -> okG (itw n w).
Proof. induction n as [|n IH]; intros w H; [exact H|]. cbn [itw]. apply IH, okG_rw, H. Qed.
Lemma rndc_app u t cin : ~ In pBp u ->
  rndc cin (u ++ t) = let '(t', c, e) := rndc cin t in let '(u1, c1, _) := rndc c u in (u1 ++ t', c1, e).
Proof.
  induction u as [|x u IH]; intro Hb.
  - cbn [app rndc]. destruct (rndc cin t) as [[t' c] e]. reflexivity.
  - assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    assert (Hb' : ~ In pBp u) by (intro; apply Hb; right; assumption).
    cbn [app]. destruct x; try congruence; cbn [rndc]; rewrite (IH Hb');
      destruct (rndc cin t) as [[t' c] e]; destruct (rndc c u) as [[u1 c1] e1]; reflexivity.
Qed.
Lemma nfrz_len w : (N.to_nat (nfrz w) <= length w)%nat.
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [nfrz length]. destruct (nfz x); lia. Qed.
Lemma nfrz_rw w : (nfrz (rw w) <= nfrz w + 1)%N.
Proof.
  unfold rw. destruct (rnd w) as [[w' c] e] eqn:E. cbn [fst].
  destruct (rnd_law w w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]).
  - destruct (rndc_law w true w' c true Hb E) as (_ & _ & _ & HF & _). cbn [b2n] in HF. lia.
  - lia.
Qed.
Lemma reach m : forall u s, okG s -> (2 * length u + N.to_nat (nfrz (u ++ s)) <= m)%nat ->
  exists n, (n <= m)%nat /\ okG (itw n (u ++ s)).
Proof.
  induction m as [|m IH]; intros u s Hs Hm.
  - destruct u; [|cbn [length] in Hm; lia]. exists O. split; [lia|exact Hs].
  - destruct u as [|y u'] eqn:EU; [exists O; split; [lia|exact Hs]|]. rewrite <- EU in *.
    assert (Hne : u <> []) by (subst u; discriminate). clear EU y u'.
    destruct (bfree_or_split u) as [Hb | (a & b & -> & Ha)].
    + destruct (exists_last Hne) as (u0 & x & ->).
      assert (Hb0 : ~ In pBp u0) by (intro; apply Hb, in_or_app; left; assumption).
      assert (ER : rw ((u0 ++ [x]) ++ s) = fst (fst (rndc (snd (fst (rnd (x :: s)))) u0)) ++ rw (x :: s)).
      { rewrite <- app_assoc. cbn [app]. unfold rw at 1, rnd at 1. rewrite (rndc_app u0 (x :: s) true Hb0).
        unfold rw. fold (rnd (x :: s)). destruct (rnd (x :: s)) as [[t' c] e]. cbn [fst snd].
        destruct (rndc c u0) as [[u1 c1] e1]. reflexivity. }
      set (u1 := fst (fst (rndc (snd (fst (rnd (x :: s)))) u0))) in ER.
      assert (L1 : length u1 = length u0) by apply lin3c1_entry.rndc_len.
      pose proof (nfrz_rw ((u0 ++ [x]) ++ s)) as HF. rewrite ER in HF.
      rewrite length_app in Hm. cbn [length] in Hm.
      destruct (IH u1 (rw (x :: s)) (okG_rnd1 x s Hs) ltac:(lia)) as (n & Hn & Hok).
      exists (S n). split; [lia|]. cbn [itw]. rewrite ER. exact Hok.
    + assert (ER : rw ((a ++ pBp :: b) ++ s) = (fst (fst (rndc false a)) ++ pC :: b) ++ s).
      { rewrite <- !app_assoc. cbn [app]. unfold rw, rnd. rewrite (rndc_split a (b ++ s) true Ha).
        destruct (rndc false a) as [[a1 c1] e1]. reflexivity. }
      set (a1 := fst (fst (rndc false a))) in ER.
      assert (L1 : length a1 = length a) by apply lin3c1_entry.rndc_len.
      assert (HF : (nfrz (rw ((a ++ pBp :: b) ++ s)) < nfrz ((a ++ pBp :: b) ++ s))%N).
      { unfold rw. destruct (rnd ((a ++ pBp :: b) ++ s)) as [[w' c] e] eqn:E. cbn [fst].
        destruct (rnd_law _ w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]); [|lia].
        exfalso. apply Hb. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
      rewrite ER in HF. rewrite !length_app in Hm. cbn [length] in Hm.
      destruct (IH (a1 ++ pC :: b) s Hs) as (n & Hn & Hok).
      { rewrite length_app. cbn [length]. lia. }
      exists (S n). split; [lia|]. cbn [itw]. rewrite ER. exact Hok.
Qed.
Theorem reachG w : exists n, (n <= 2 * length w + N.to_nat (nfrz w))%nat /\ (n <= 3 * length w)%nat /\ okG (itw n w).
Proof.
  destruct (reach (2 * length w + N.to_nat (nfrz w)) w [] I) as (n & Hn & Hok).
  { rewrite app_nil_r. lia. }
  rewrite app_nil_r in Hok. exists n. pose proof (nfrz_len w). split; [exact Hn|]. split; [lia|exact Hok].
Qed.
Lemma itw_add a : forall b w, itw (a + b) w = itw b (itw a w).
Proof. induction a as [|a IH]; intros b w; [reflexivity|]. cbn [Nat.add itw]. apply IH. Qed.
Corollary reach_ge w n : (3 * length w <= n)%nat -> okG (itw n w).
Proof.
  intro H. destruct (reachG w) as (k & _ & Hk & Hok).
  replace n with (k + (n - k))%nat by lia. rewrite itw_add. apply okG_itw. exact Hok.
Qed.
End lin3e88_norm.

Module lin3e51_sweepv.
Import lin3d25_train lin3d28_dd lin3e50_btrain lin3e51_wakef.
Local Open Scope N_scope.
Inductive sobj := OA (gs : list N) (g : N) | OB (p : nat) (g2 : N) | OT (hs : list N) (g : N).
Fixpoint objsV (os : list sobj) (rr : side) : side :=
  match os with
  | [] => rr
  | OA gs g :: t => trainR (map N.to_nat gs) (Dd *> [S0]^^(N.to_nat g) *> objsV t rr)
  | OB p g2 :: t => fzB p ([S0]^^(N.to_nat g2) *> objsV t rr)
  | OT hs g :: t => trainR (map N.to_nat hs) (Db *> [S0]^^(N.to_nat g) *> objsV t rr)
  end.
End lin3e51_sweepv.

Module lin3e51_vseg.
Import lin3e17_val lin3e48_abse.
Local Open Scope N_scope.
Inductive seg := SG (h : N) | SD (q0 m : nat).
Fixpoint dsegN (q0 m : nat) : list N := match m with O => [] | S m' => 6 * lin3e0_fastphi.LpF (q0 + m') :: dsegN q0 m' end.
Definition exps (s : seg) : list N := match s with SG h => [h] | SD q0 m => dsegN q0 m end.
Fixpoint expand (ss : list seg) : list N := match ss with [] => [] | s :: t => exps s ++ expand t end.
Lemma dtsN_dseg p : dtsN p = dsegN 0 p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN dsegN Nat.add]. rewrite IH. reflexivity. Qed.
Lemma six_L j : 6 * lin3e0_fastphi.LpF j + 2 = 2 * 4 ^ N.of_nat (S j).
Proof. rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e0_fastphi.LpN_q j). lia. Qed.
Lemma six_LZ j : (Z.of_N (6 * lin3e0_fastphi.LpF j) = 8 * 4 ^ Z.of_nat j - 2)%Z.
Proof.
  pose proof (six_L j) as H. apply (f_equal Z.of_N) in H.
  rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 2) with 2%Z in H. change (Z.of_N 4) with 4%Z in H.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia. lia.
Qed.
Lemma six_mod j : (6 * lin3e0_fastphi.LpF j) mod 4 = 2.
Proof.
  pose proof (six_L j) as H. rewrite Nat2N.inj_succ, N.pow_succ_r' in H.
  replace (6 * lin3e0_fastphi.LpF j) with (2 + (2 * 4 ^ N.of_nat j - 1) * 4) by lia.
  rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma absI_dseg q0 m : forall I,
  (15 * absI I (dsegN q0 m) = 15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1))%Z.
Proof.
  induction m as [|m IH]; intro I; [cbn [dsegN absI]; change (4 ^ Z.of_nat 0)%Z with 1%Z; lia|].
  cbn [dsegN absI]. rewrite IH, six_LZ, Nat2Z.inj_add, Z.pow_add_r, Nat2Z.inj_succ, Z.pow_succ_r by lia.
  ring.
Qed.
Definition absIseg (q0 m : nat) (I : Z) : Z :=
  ((15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1)) / 15)%Z.
Lemma absIseg_eq q0 m I : absIseg q0 m I = absI I (dsegN q0 m).
Proof. unfold absIseg. rewrite <- absI_dseg, Z.mul_comm. apply Z.div_mul. lia. Qed.
End lin3e51_vseg.

Module lin3e58_hand.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry lin3e51_wake.
Lemma c_bounce : forall l r, l {{B}}> [1;1;0;1;1;1;1;1;1] *> r -[tm]->* l {{C}}> [1;0;0;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_base2 : forall l r, l <* <[1;1;0] {{B}}> [1;0] *> r -[tm]->* l <* <[1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Local Open Scope nat_scope.
Lemma base2 l K R r : CBr l (2 :: K) [] ([S1] *> rs (T1 :: R) r) -[tm]->* CBr (base (ls l K) 2) [3] R r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_base2 (ls l K) ([S1;S1;S1] *> rs R r)).
Qed.
Lemma bounce8 l K R r :
  CBr l K [] ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: R) r) -[tm]->* CHr l (2 :: 2 :: K) [Tp; Tp; Tp] ([S1;S1;S1;S1] *> rs R r).
Proof.
  change ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: R) r) with (rs [T0; T0] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> rs R r)).
  eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|].
  unfold CBr, CHr. cbn [rs rc Str_app app].
  exact (c_bounce (ls l (2 :: 2 :: K)) (rs R r)).
Qed.
Lemma phiO_split p : 2 <= p ->
  phiO p (2 * Lp p - 1) = 2 :: 0 :: 1 :: 0 :: dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0] /\
  phiO (p - 1) (2 * Lp (p - 1) - 2) = 2 :: 0 :: dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0].
Proof.
  intro Hp. destruct p as [|p]; [lia|]. replace (S p - 1) with p by lia.
  pose proof (Lp_ge5 p ltac:(lia)) as H5. unfold phiO. cbn [Lp].
  replace (2 * (4 * Lp p + 1) - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * (4 * Lp p + 1) - 1 <=? 4 * Lp p + 1) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 2 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * (4 * Lp p + 1) - 1 - (4 * Lp p + 1) - 1) with (4 * Lp p - 1) by lia.
  replace (2 * Lp p - 2 - Lp p - 1) with (Lp p - 3) by lia.
  rewrite (blkS_A p (4 * Lp p - 1)) by lia.
  replace (4 * Lp p - 1 - 3 * Lp p - 2) with (Lp p - 3) by lia.
  split; reflexivity.
Qed.
Definition hcost (p : nat) : nat := if snd (rnd (blk (p - 1) (Lp (p - 1) - 3))) then 4 else 0.
Lemma woken_round p : 2 <= p ->
  roundT (enc (phiO (p - 1) (2 * Lp (p - 1) - 2))) t1 = Some (enc (phiO (p - 1) (2 * Lp (p - 1) - 3)), t1, hcost p).
Proof.
  intro Hp. destruct (phiO_split p Hp) as [_ E2]. rewrite E2.
  destruct p as [|p]; [lia|]. replace (S p - 1) with p in * by lia.
  pose proof (Lp_ge5 p ltac:(lia)) as H5.
  destruct (rnd_blk p (Lp p - 3) ltac:(lia)) as [e He].
  pose proof (bridge [0] (blk p (Lp p - 3)) t1 ltac:(repeat constructor) (or_intror eq_refl)) as HB. rewrite He in HB.
  unfold hcost. replace (S p - 1) with p by lia. rewrite He. cbn [snd].
  cbn [app] in HB. rewrite HB.
  unfold predw. replace (Lp p - 3 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [addLast].
  unfold phiO.
  replace (2 * Lp p - 3 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 3 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 3 - Lp p - 1) with (Lp p - 3 - 1) by lia. reflexivity.
Qed.
Section HAND.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Lemma Y_split : exists Z, Y = T0 :: T1 :: T0 :: Z /\ Tp :: T1 :: T0 :: Z = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)).
Proof.
  destruct (phiO_split p Hp) as [E1 E2]. rewrite E1 in EY. rewrite E2.
  exists (enc (dg (blk (p - 1) (Lp (p - 1) - 3)) ++ [0])). split; [|reflexivity].
  cbn [enc dt repeat app] in EY. injection EY as ->. reflexivity.
Qed.
Lemma hand_round1 X w1 e1 l n Z r : ~ In pBp X -> rndc false X = (w1, false, e1) ->
  cfgR l n (rgw U X) (tc t1 *> [S1]^^7 *> rs (T1 :: T0 :: T1 :: T0 :: Z) r) -[tm]->+
  cfgR l (3 + n) (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) (tc t1 *> rs (T1 :: T0 :: Z) r).
Proof.
  intros Hb E.
  eapply progress_evstep_trans; [exact (sweep_word U HU X w1 false e1 l n _ Hb E)|].
  rewrite addLast_false.
  set (D := (1 :: U) ++ dg w1).
  eapply evstep_trans; [exact (bounce8 (base l (3 + n)) (stk (D ++ [0])) (T1 :: T0 :: Z) r)|].
  replace (2 :: 2 :: stk (D ++ [0])) with (stk (D ++ [0; 0; 0])).
  2:{ replace (D ++ [0; 0; 0]) with (((D ++ [0]) ++ [0]) ++ [0]) by (rewrite <- !app_assoc; reflexivity). rewrite !stk_snoc. reflexivity. }
  assert (HW : walk (stk (D ++ [0; 0; 0])) [Tp; Tp; Tp] = Some (enc (inc_head (D ++ [0; 0; 0])) ++ [Tp; Tp])).
  { rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l (3 + n)) _ HW (ex_intro _ [Tp; Tp] (or_intror eq_refl)))|].
  unfold cfgR, CHr, D. cbn [app inc_head]. rewrite <- !app_assoc. cbn [app].
  replace (enc (2 :: U ++ dg w1 ++ [0; 0; 0; 2])) with (enc (2 :: U ++ dg w1 ++ [0; 0; 0]) ++ [Tp; T1]).
  2:{ change (2 :: U ++ dg w1 ++ [0; 0; 0; 2]) with ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2]).
      change (2 :: U ++ dg w1 ++ [0; 0; 0]) with ((2 :: U) ++ dg w1 ++ [0; 0; 0]).
      rewrite !enc_app, <- !app_assoc. reflexivity. }
  rewrite !rs_app. apply evstep_refl.
Qed.
Lemma hand_round2 w1 w2 c2 e2 l n Z r : ~ In pBp w1 -> rndc false w1 = (w2, c2, e2) ->
  Tp :: T1 :: T0 :: Z = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) ->
  cfgR l n (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) (tc t1 *> rs (T1 :: T0 :: Z) (tc t1 *> [S0]^^(hcost p) *> r)) -[tm]->+
  cfgR (ls (base l (3 + n)) (3 :: 3 :: 2 :: stk (addLast c2 (1 :: U) ++ dg w2))) 2
       (enc (phiO (p - 1) (2 * Lp (p - 1) - 3))) (tc t1 *> r).
Proof.
  intros Hb E EZ.
  change (enc ((2 :: U) ++ dg w1 ++ [0; 0; 0; 2])) with (Tp :: T1 :: enc (U ++ dg w1 ++ [0; 0; 0; 2])).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  set (V := addLast c2 (1 :: U) ++ dg w2).
  assert (HS : sweepE [3] (enc (U ++ dg w1 ++ [0; 0; 0; 2])) = End (2 :: 3 :: 3 :: 2 :: stk V)).
  { rewrite !enc_app. change [3] with (stk [1]). rewrite sw01 by exact HU. cbn [app].
    rewrite (sw_pairs w1 (1 :: U) _) by (discriminate || exact Hb). rewrite E. fold V.
    assert (HVn : V <> []).
    { unfold V. intro Hn. apply app_eq_nil in Hn. destruct Hn as [Hn _]. revert Hn. apply addLast_ne. discriminate. }
    destruct (exists_last HVn) as [V' [v0 ->]]. rewrite stk_snoc.
    reflexivity. }
  eapply evstep_trans; [apply (sweepE_end _ [3] _ _ _ HS)|].
  eapply evstep_trans; [exact (base2 (base l (3 + n)) (3 :: 3 :: 2 :: stk V) (T0 :: Z) (tc t1 *> [S0]^^(hcost p) *> r))|].
  pose proof (woken_round p Hp) as HR. rewrite <- EZ in HR.
  exact (after_gadget _ _ _ _ _ _ r HR).
Qed.
Theorem hand_contact X w1 e1 w2 c2 e2 l n r : ~ In pBp X -> rndc false X = (w1, false, e1) ->
  ~ In pBp w1 -> rndc false w1 = (w2, c2, e2) ->
  cfgR l n (rgw U X) (tc t1 *> [S1]^^7 *> rs (T1 :: Y) (tc t1 *> [S0]^^(hcost p) *> r)) -[tm]->+
  cfgR (ls (base l (6 + n)) (3 :: 3 :: 2 :: stk (addLast c2 (1 :: U) ++ dg w2))) 2
       (enc (phiO (p - 1) (2 * Lp (p - 1) - 3))) (tc t1 *> r).
Proof.
  intros Hb E Hb1 E1. destruct Y_split as (Z & -> & EZ).
  eapply progress_trans; [exact (hand_round1 X w1 e1 l n Z _ Hb E)|].
  exact (hand_round2 w1 w2 c2 e2 l (3 + n) Z r Hb1 E1 EZ).
Qed.
End HAND.
End lin3e58_hand.

Module lin3e82_step.
Import lin3e17_any.
Local Open Scope N_scope.
Lemma Ew_4 w : exists z, Ew w = (4 * z)%Z.
Proof.
  induction w as [|x v [z IH]]; [exists 0%Z; reflexivity|]. cbn [Ew]. rewrite p4S, IH.
  exists (edg x * 4 ^ Z.of_nat (length v) + z)%Z. ring.
Qed.
End lin3e82_step.

Module lin3e54_endl.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e51_wakef.
Local Open Scope N_scope.
Definition fzcellsW (p : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (T1 :: tl (tl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3e0_fastphi.LpF p - 1)))))).
Lemma fzcellsW_eq p r : fzcellsW p *> r = fzB p r.
Proof.
  unfold fzcellsW, fzB, fzr. rewrite lin3e1b_fastphi2.phiFNW2_eq, lin3e0_fastphi.LpF_eq, rs_flat, Str_app_assoc. reflexivity.
Qed.
End lin3e54_endl.
