(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d28_to_d44_partial d40_to_r20_jumpc e12_to_e40_clsx
 e16_to_e16_chk e17_to_e19_step.
From L3 Require lin3e17_abs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e12_place.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death
 lin3d40_hp lin3m1_shed lin3d44_partial lin3e9_unit.
Definition dtr (P : nat) : list nat := map Datatypes.S (List.tl (Mdeath P 2)).
Lemma Mdeath_hd P : 1 <= P -> List.hd 0%nat (Mdeath P 2) = 6 * Lp P - 1.
Proof.
  intro HP. destruct P as [|[|p]]; [lia|reflexivity|].
  change (Mdeath (S (S p)) 2) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + 2)) :: Mdeath (S p) 2). cbn [List.hd].
  pose proof (Lp_pos (S (S p))). lia.
Qed.
Lemma dtr_S p : dtr (S (S p)) = 6 * Lp (S p) :: dtr (S p).
Proof.
  unfold dtr. change (Mdeath (S (S p)) 2) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + 2)) :: Mdeath (S p) 2). cbn [List.tl].
  destruct p as [|p'].
  - reflexivity.
  - change (Mdeath (S (S p')) 2) with ((3 + (3 * (2 * Lp (S (S p')) - 2) + 2)) :: Mdeath (S p') 2). cbn [map List.tl].
    f_equal. pose proof (Lp_pos (S (S p'))). lia.
Qed.
Theorem e12_place P s n G l0 R : 1 <= P -> (s <= 2 * LpN (S P))%N -> (bOf (S P) s <= G)%N ->
  (Uout P + Kd P <= Z.of_N (G - bOf (S P) s))%Z ->
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R) -[tm]->+
  ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n] {{C}}>
    [S1] *> [S0]^^(6 * Lp P + 2) *>
      trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(Z.to_nat (Z.of_N (G - bOf (S P) s) - Uout P - Kd P)) *> R).
Proof.
  intros HP Hs Hb Hr.
  pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
  destruct (flevel_spec (S P) t1 s G _ l0 (N.to_nat n) R (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
  replace (S P - 1) with P in R1 by lia.
  eapply evstep_progress_trans; [exact R1|].
  set (r := (G - bOf (S P) s)%N) in *.
  set (lb := ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]).
  pose proof (train_free_x P (Z.of_N r - Uout P) (N.to_nat r) lb [] [] 2 R HP (Forall_nil _) ltac:(lia) ltac:(lia)) as T.
  change (fresh P) with (2 * Lp P - 2) in T. cbn [app] in T.
  change (ls lb []) with lb in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd P HP) in T.
  change (fw [] (repeat Tp (S (6 * Lp P - 1)))) with (repeat Tp (S (6 * Lp P - 1))) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite !rs_rep in T. fold (dtr P) in T.
  pose proof (Lp_pos P) as HL.
  replace (S (6 * Lp P - 1)) with (6 * Lp P) in T by lia.
  replace ([S1; S0] *> [S0] ^^ (6 * Lp P) *> [S0] *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (Z.of_N r - Uout P - Kd P) *> R))
    with ([S1] *> [S0] ^^ (6 * Lp P + 2) *> trainR (dtr P)
             (mk6 *> [S0] ^^ 6 *> Ddeath *> [S0] ^^ Z.to_nat (Z.of_N r - Uout P - Kd P) *> R)) in T.
  { exact T. }
  rewrite zeros_r. replace (6 * Lp P + 2) with (S (S (6 * Lp P))) by lia. reflexivity.
Qed.
Lemma sixL p : (6 * LpN p + 2 = 2 * 4 ^ N.of_nat (S p))%N.
Proof. rewrite pow4_Lp. lia. Qed.
Definition placeB (P : nat) (s G : N) : option N :=
  if ((s <=? 2 * LpN (S P)) && (bOf (S P) s <=? G))%N then
    let y := (Z.of_N (G - bOf (S P) s) - lin3d25_window.UoN P - lin3s6_kd.KdC P)%Z in
    if (0 <=? y)%Z then Some (Z.to_N y) else None
  else None.
Theorem e12_placeB P s n G g l0 R : 1 <= P -> placeB P s G = Some g ->
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R) -[tm]->+
  ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n] {{C}}>
    [S1] *> [S0]^^(6 * Lp P + 2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> R).
Proof.
  intros HP H. unfold placeB in H.
  destruct ((s <=? 2 * LpN (S P)) && (bOf (S P) s <=? G))%N eqn:E; [|discriminate].
  apply andb_prop in E as [E1 E2]. apply N.leb_le in E1, E2. cbv zeta in H.
  rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq in H.
  destruct (Z.leb_spec 0 (Z.of_N (G - bOf (S P) s) - Uout P - Kd P)) as [Hy|]; [|discriminate].
  injection H as <-. rewrite Z_N_nat.
  exact (e12_place P s n G l0 R HP E1 E2 ltac:(lia)).
Qed.
End lin3e12_place.

Module lin3e17_val.
Import lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train.
Local Open Scope N_scope.
Fixpoint dtsN (p : nat) : list N := match p with O => [] | S p' => 6 * lin3e0_fastphi.LpF p' :: dtsN p' end.
Lemma dtsN_length p : length (dtsN p) = p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN length]. rewrite IH. reflexivity. Qed.
Lemma dts_train P r : (1 <= P)%nat ->
  trainR (lin3e12_place.dtr P) (mk6 *> [S0]^^6 *> r) = trainR (map N.to_nat (dtsN P)) r.
Proof.
  intro HP. destruct P as [|P]; [lia|]. clear HP. induction P as [|p IH].
  - reflexivity.
  - rewrite lin3e12_place.dtr_S. cbn [dtsN map trainR]. rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (N.to_nat (6 * N.of_nat (Lp (S p)))) with (6 * Lp (S p))%nat by lia. rewrite IH. reflexivity.
Qed.
End lin3e17_val.

Module lin3e17_law.
Import lin3r_rules lin3t_round lin3b1_jump lin3c3_marker lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val.
Local Open Scope N_scope.
Fixpoint cK (p : nat) : Z :=
  match p with O => 0%Z | S p' => (4 ^ Z.of_nat p' * (24 * Z.of_N (LpN (S p')) - 16) + cK p')%Z end.
Fixpoint qK (p : nat) : N := match p with O => 0 | S p' => 6 * LpN (S p') + qK p' end.
Lemma LpN_Z p : (3 * Z.of_N (LpN p) = 4 ^ Z.of_nat (S p) - 1)%Z.
Proof. pose proof (pow4_Lp p) as E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow, nat_N_Z in E. lia. Qed.
Lemma cK_closed p : (15 * cK p = 8 * 16 ^ Z.of_nat (S p) - 30 * 4 ^ Z.of_nat (S p) - 8)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [cK]. pose proof (LpN_Z (S p)) as EL.
  rewrite !Nat2Z.inj_succ in *. rewrite !Z.pow_succ_r in * by lia.
  set (a := (4 ^ Z.of_nat p)%Z) in *. set (b := (16 ^ Z.of_nat p)%Z) in *.
  assert (Eab : (b = a * a)%Z).
  { unfold a, b. change 16%Z with (4 * 4)%Z. rewrite Z.pow_mul_l. reflexivity. }
  nia.
Qed.
Lemma pow4S k : (4 ^ Z.of_nat (S k) = 4 * 4 ^ Z.of_nat k)%Z.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma qK_closed p : (3 * Z.of_N (qK p) = 2 * 4 ^ Z.of_nat (S (S p)) - 32 - 6 * Z.of_nat p)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [qK]. pose proof (LpN_Z (S p)) as EL.
  rewrite N2Z.inj_add, N2Z.inj_mul. rewrite (pow4S (S (S p))). rewrite Nat2Z.inj_succ. change (Z.of_N 6) with 6%Z. lia.
Qed.
Lemma absT_dts p : forall T, absT T (6 * LpN p - 4) (dtsN p) = (4 ^ Z.of_nat p * T - cK p)%Z.
Proof.
  induction p as [|p IH]; intro T; [cbn [dtsN absT cK Z.of_nat]; rewrite Z.pow_0_r; lia|].
  cbn [dtsN absT cK]. rewrite lin3e0_fastphi.LpF_eq, IH.
  pose proof (LpN_pos (S p)). rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  replace (Z.of_N (6 * LpN (S p) - 4 - 2)) with (6 * Z.of_N (LpN (S p)) - 6)%Z by lia. ring.
Qed.
Lemma absQ_dts p : absQ (6 * LpN p - 4) (dtsN p) = qK p.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [dtsN absQ qK]. rewrite lin3e0_fastphi.LpF_eq, IH.
  pose proof (LpN_pos (S p)). lia.
Qed.
Fixpoint absG (G : N) (hs : list N) : N := match hs with [] => G | h :: hs' => absG (h - 4) hs' end.
End lin3e17_law.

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

Module lin3e17_ddj.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word.
Local Open Scope nat_scope.
Definition ddLd : list nat := [1; 2; 1; 0; 1; 2; 1; 0; 0; 0; 2; 0].
Definition itLd : list nat := [0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 2; 0].
Lemma ddj_word hb u : NF u ->
  ddcontact (reg hb (u ++ [pB; pDp; pB])) = Some (enc ([2] ++ (hdd hb :: dg u) ++ ddLd)).
Proof.
  intro Hu. unfold reg. set (w := u ++ [pB; pDp; pB]).
  change (enc ((2 :: [hdd hb]) ++ dg w ++ [0])) with (Tp :: T1 :: enc ([hdd hb] ++ dg w ++ [0])).
  cbn [ddcontact]. rewrite enc_app. change [3] with (stk [1]). rewrite (sw01 [hdd hb] [1] _ (hdd_le hb)).
  rewrite enc_app.
  assert (Hnb : ~ In pBp w).
  { unfold w. intro Hi. apply in_app_or in Hi as [Hi|[Hi|[Hi|[Hi|[]]]]]; try discriminate. exact (NF_noBp u Hu Hi). }
  rewrite (sw_pairs w ([1] ++ [hdd hb]) _ ltac:(discriminate) Hnb).
  unfold w. rewrite (rndc_NF_nc u Hu [pB; pDp; pB] false [pBp; lin3k_phi.pA; pB] true eq_refl).
  rewrite addLast_false. cbn [enc dt app sweepE]. rewrite dg_app. cbn [dg pdig app].
  set (V' := [1; hdd hb] ++ dg u ++ [1; 2; 1; 0; 1]).
  replace (1 :: hdd hb :: dg u ++ [1; 2; 1; 0; 1; 1]) with (V' ++ [1])
    by (unfold V'; cbn [app]; rewrite <- !app_assoc; reflexivity).
  rewrite stk_snoc. cbn [ddend Nat.add].
  replace (2 :: 2 :: 2 :: 3 :: 4 :: stk V') with (stk (V' ++ [2; 1; 0; 0; 0]))
    by (unfold stk; rewrite map_app, rev_app_distr; reflexivity).
  rewrite walk_stk by (try reflexivity; unfold V'; discriminate).
  f_equal. cbn [tl0]. change [Tp; T1; T0] with (enc [2; 0]). rewrite <- enc_app. f_equal.
  unfold V', ddLd. cbn [app inc_head]. rewrite <- !app_assoc. reflexivity.
Qed.
Definition mkp (a b : nat) : ps :=
  match a, b with O, O => pC | O, _ => pD | _, O => lin3k_phi.pA | _, _ => pB end.
Fixpoint shp (d : nat) (u : list ps) : list ps :=
  match u with [] => [] | x :: u' => mkp d (phi_ x) :: shp (plo x) u' end.
Fixpoint lastlo (d : nat) (u : list ps) : nat := match u with [] => d | x :: u' => lastlo (plo x) u' end.
Lemma shp_length u : forall d, length (shp d u) = length u.
Proof. induction u as [|x u IH]; intro d; [reflexivity|]. cbn [shp length]. rewrite IH. reflexivity. Qed.
Lemma shp_NF u : forall d, NF (shp d u).
Proof.
  induction u as [|x u IH]; intro d; [constructor|]. cbn [shp]. constructor; [|apply IH].
  destruct d as [|d]; destruct (phi_ x); reflexivity.
Qed.
Lemma lastlo_le u : forall d, (d <= 1)%nat -> NF u -> (lastlo d u <= 1)%nat.
Proof.
  induction u as [|x u IH]; intros d Hd Hu; [exact Hd|]. inversion Hu as [|? ? Hx Hu']; subst. cbn [lastlo].
  apply IH; [|exact Hu']. destruct x; cbn in Hx; try discriminate; cbn; lia.
Qed.
Lemma shp_dg u : forall d, (d <= 1)%nat -> NF u -> d :: dg u = dg (shp d u) ++ [lastlo d u].
Proof.
  induction u as [|x u IH]; intros d Hd Hu; [reflexivity|]. inversion Hu as [|? ? Hx Hu']; subst.
  cbn [dg shp lastlo]. rewrite <- app_assoc.
  assert (Hl : (plo x <= 1)%nat) by (destruct x; cbn in Hx; try discriminate; cbn; lia).
  rewrite <- (IH (plo x) Hl Hu').
  destruct x; cbn in Hx; try discriminate; destruct d as [|[|d]]; try lia; reflexivity.
Qed.
Theorem Tv_shp u : forall d, (d <= 1)%nat -> NF u ->
  (2 * Tv (shp d u) + Tv u + 4 + 4 * N.of_nat (lastlo d u) = 4 * 4 ^ N.of_nat (length u) * (N.of_nat d + 1))%N.
Proof.
  induction u as [|x u IH]; intros d Hd Hu.
  - cbn [shp Tv lastlo length]. change (4 ^ N.of_nat 0)%N with 1%N. lia.
  - inversion Hu as [|? ? Hx Hu']; subst.
    assert (Hl : (plo x <= 1)%nat) by (destruct x; cbn in Hx; try discriminate; cbn; lia).
    specialize (IH (plo x) Hl Hu').
    cbn [shp Tv lastlo length]. rewrite shp_length.
    rewrite (Nat2N.inj_succ (length u)), N.pow_succ_r' in *.
    set (p := (4 ^ N.of_nat (length u))%N) in *.
    destruct x; cbn in Hx; try discriminate; destruct d as [|[|d]]; try lia;
      cbn [mkp phi_ plo tdg N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Definition wEof (hb : bool) (u : list ps) : list ps :=
  shp (hdd hb) u ++ [mkp (lastlo (hdd hb) u) 0; pD; pC; pD; pC; pDp].
Lemma hdd_le1 hb : (hdd hb <= 1)%nat.
Proof. destruct hb; cbn; lia. Qed.
Lemma wE_dg hb u : NF u -> (hdd hb :: dg u) ++ itLd = dg (wEof hb u) ++ [0].
Proof.
  intro Hu. unfold wEof, itLd. rewrite (shp_dg u (hdd hb) (hdd_le1 hb) Hu), dg_app, <- !app_assoc.
  f_equal. pose proof (lastlo_le u (hdd hb) (hdd_le1 hb) Hu) as Hl.
  destruct (lastlo (hdd hb) u) as [|[|k]]; try lia; reflexivity.
Qed.
Lemma wE_length hb u : length (wEof hb u) = (length u + 6)%nat.
Proof. unfold wEof. rewrite length_app, shp_length. reflexivity. Qed.
Theorem e17_ddj_iter hb u g l n rr : NF u -> okG (wEof hb u) -> (62 <= n)%N -> (4100 <= g)%N ->
  cfgR l (N.to_nat n) (reg hb (u ++ [pB; pDp; pB])) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
  cfgR l (N.to_nat (n + 9)%N) (enc (fst (phiFN (FE (length u + 6) tE) (idx (wEof hb u)))))
       (tc tE *> [S0]^^(N.to_nat (g - 4)%N) *> rr).
Proof.
  intros Hu Hok Hn Hg.
  rewrite (lpow_split 4%N g) by lia.
  pose proof (dd_sound _ _ l (N.to_nat n) ([S0]^^(N.to_nat (g - 4)%N) *> rr) (ddj_word hb u Hu)) as R1.
  eapply progress_evstep_trans; [exact R1|].
  assert (HU : Forall (fun d => (d <= 1)%nat) (hdd hb :: dg u)).
  { constructor; [apply hdd_le1|]. apply lin3e15_ucls.dg_le1'. exact Hu. }
  pose proof (lin3e17_cls.cit_run l (n + 3)%N (g - 4)%N (hdd hb :: dg u) rr ltac:(lia) ltac:(lia) HU) as R2.
  replace (3 + N.to_nat n)%nat with (N.to_nat (n + 3)%N) by lia.
  replace (n + 9)%N with (n + 3 + 6)%N by lia.
  eapply evstep_trans; [exact R2|].
  destruct (okG_blk _ Hok) as (_ & _ & Hb). rewrite wE_length in Hb.
  cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb.
  fold itLd. rewrite (wE_dg hb u Hu). apply evstep_refl.
Qed.
End lin3e17_ddj.

Module lin3e17_bval.
Import lin3k_phi lin3b1_jump lin3r20_round lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_ddj lin3e17_law.
Theorem Ev_wE hb u : NF u ->
  (Ev (wEof hb u) + 32 * Ev (u ++ [pB; pDp; pB]) =
   2048 * 4 ^ Z.of_nat (S (length u)) * (Z.of_nat (hdd hb) + 1) + 12)%Z.
Proof.
  intro Hu. unfold wEof. rewrite (Ev_app u _ Hu), (Ev_app (shp (hdd hb) u) _ (shp_NF u (hdd hb))).
  pose proof (Tv_shp u (hdd hb) (hdd_le1 hb) Hu) as ET. apply (f_equal Z.of_N) in ET.
  rewrite !N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, !nat_N_Z in ET.
  pose proof (lastlo_le u (hdd hb) (hdd_le1 hb) Hu) as Hl.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  set (p := (4 ^ Z.of_nat (length u))%Z) in *.
  assert (E1 : Ev [pB; pDp; pB] = 120%Z) by reflexivity.
  rewrite E1. cbn [length].
  change (4 ^ Z.of_nat 3)%Z with 64%Z. change (4 ^ Z.of_nat 6)%Z with 4096%Z.
  change (Z.of_N 4) with 4%Z in ET. change (Z.of_N 2) with 2%Z in ET. change (Z.of_N 1) with 1%Z in ET.
  destruct (lastlo (hdd hb) u) as [|[|k]]; [| |lia].
  - assert (E2 : Ev [mkp 0 0; pD; pC; pD; pC; pDp] = 4364%Z) by reflexivity. rewrite E2.
    change (Z.of_nat 0) with 0%Z in ET. lia.
  - assert (E2 : Ev [mkp 1 0; pD; pC; pD; pC; pDp] = 12556%Z) by reflexivity. rewrite E2.
    change (Z.of_nat 1) with 1%Z in ET. lia.
Qed.
Lemma cells_wE hb u : NF u -> (cellsW (wEof hb u) + 2 = cellsW (u ++ [pB; pDp; pB]) + N.of_nat (hdd hb))%N.
Proof.
  intro Hu. pose proof (wE_dg hb u Hu) as E. apply (f_equal dsum) in E.
  rewrite !dsum_app in E. cbn [dsum itLd] in E.
  pose proof (dsum_dg (wEof hb u)) as D1. pose proof (dsum_dg u) as D2.
  rewrite cellsW_app'. cbn [cellsW ccl]. lia.
Qed.
Definition CB (q : nat) (h : nat) : Z :=
  (32 * cK (q - 1) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (Z.of_nat h + 1) + Z.of_N (qK (q - 1)) + Z.of_nat h
   + 2 * Z.of_nat q + 26)%Z.
End lin3e17_bval.
