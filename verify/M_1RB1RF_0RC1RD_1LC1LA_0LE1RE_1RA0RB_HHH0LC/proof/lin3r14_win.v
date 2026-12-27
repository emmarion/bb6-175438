From L3 Require Import r13_to_r13_tlaw.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s7_child lin3s8_bor lin3r13_tlaw.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma pow4_pos (a : nat) : 4 ^ N.of_nat a <> 0.
Proof. apply N.pow_nonzero. lia. Qed.
Lemma digit_mod T (a b : nat) : (a < b)%nat ->
  ((T mod 4 ^ N.of_nat b) / 4 ^ N.of_nat a) mod 4 = (T / 4 ^ N.of_nat a) mod 4.
Proof.
  intro Hab.
  replace (4 ^ N.of_nat b) with (4 ^ N.of_nat a * (4 * 4 ^ N.of_nat (b - S a)))
    by (rewrite <- pow4_S, <- N.pow_add_r; f_equal; lia).
  rewrite N.Div0.mod_mul_r.
  pose proof (N.mod_lt T (4 ^ N.of_nat a) (pow4_pos a)) as Hlt.
  rewrite N.mul_comm, N.div_add by apply pow4_pos.
  rewrite N.div_small by exact Hlt. rewrite N.add_0_l.
  rewrite N.Div0.mod_mul_r. rewrite N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod.
Qed.
Lemma lowW_mod T h : forall b, (h < b)%nat -> lowW (T mod 4 ^ N.of_nat b) h = lowW T h.
Proof.
  induction h as [|h IH]; intros b Hb; [reflexivity|]. rewrite !lowW_S. rewrite digit_mod by lia.
  rewrite IH by lia. reflexivity.
Qed.
Definition winOK (u : N) (j : nat) : bool :=
  negb ((u / 4 ^ N.of_nat j) mod 4 =? 3) && okb (lowW u j).
Lemma winOK_mod u j b : (j < b)%nat -> winOK (u mod 4 ^ N.of_nat b) j = winOK u j.
Proof. intro H. unfold winOK. rewrite digit_mod, lowW_mod by lia. reflexivity. Qed.
Lemma hlev_spec D : let h := N.to_nat (N.log2 (D + 7) / 2 + 1) in
  4 ^ N.of_nat (h - 1) <= D + 7 /\ D + 7 < 4 ^ N.of_nat h /\ (1 <= h)%nat.
Proof.
  intro h. pose proof (N.log2_spec (D + 7) ltac:(lia)) as [H1 H2].
  set (L := N.log2 (D + 7)) in *.
  assert (EL : L = 2 * (L / 2) + L mod 2) by (apply N.Div0.div_mod).
  assert (Hm : L mod 2 < 2) by (apply N.mod_lt; lia).
  assert (Eh : N.of_nat h = L / 2 + 1) by (unfold h; lia).
  assert (Eh1 : N.of_nat (h - 1) = L / 2) by (unfold h; lia).
  rewrite Eh, Eh1. replace 4 with (2 ^ 2) by reflexivity. rewrite <- !N.pow_mul_r.
  split; [|split; [|unfold h; lia]].
  - eapply N.le_trans; [|exact H1]. apply N.pow_le_mono_r; lia.
  - eapply N.lt_le_trans; [exact H2|]. apply N.pow_le_mono_r; (clear - EL L;lia).
Qed.
Lemma pow4_lt_mono (a b : nat) : 4 ^ N.of_nat a < 4 ^ N.of_nat b -> (a < b)%nat.
Proof.
  intro H. destruct (Nat.lt_ge_cases a b) as [|Hge]; [assumption|].
  exfalso. assert (4 ^ N.of_nat b <= 4 ^ N.of_nat a) by (apply N.pow_le_mono_r; lia). lia.
Qed.
Theorem critb8_win W P (j : nat) : NF W -> length W = P -> (1 <= j)%nat -> (j < P)%nat ->
  sD W + 7 < 4 ^ N.of_nat j -> 4 ^ N.of_nat j <= 256 * (sD W + 7) -> winOK (Tv W) j = true ->
  critb8 P (Tv W) (sD W) = true.
Proof.
  intros Hn Hl Hj1 HjP Hlo Hhi Hw. unfold critb8.
  destruct (hlev_spec (sD W)) as (H1 & H2 & H3).
  set (h := N.to_nat (N.log2 (sD W + 7) / 2 + 1)) in *.
  assert (Hhj : (h <= j)%nat).
  { assert (4 ^ N.of_nat (h - 1) < 4 ^ N.of_nat j) by lia. apply pow4_lt_mono in H. lia. }
  assert (Hjh : (j <= h + 3)%nat).
  { assert (E : 4 ^ N.of_nat j = 256 * 4 ^ N.of_nat (j - 4) \/ (j < 4)%nat).
    { destruct (Nat.lt_ge_cases j 4) as [|Hj4]; [right; assumption|left].
      replace j with (4 + (j - 4))%nat at 1 by (clear - Hj4 h;lia). rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. }
    destruct E as [E|E]; [|lia].
    assert (4 ^ N.of_nat (j - 4) < 4 ^ N.of_nat h) by lia. apply pow4_lt_mono in H. lia. }
  assert (Hc : critbH P (Tv W) (sD W) j = true).
  { unfold critbH. destruct (Nat.leb_spec P j) as [|_]; [lia|].
    unfold winOK in Hw. apply andb_prop in Hw as [Hd Hok].
    rewrite Hd, Hok. replace (sD W + 7 <=? 4 ^ N.of_nat j) with true by (symmetry; apply N.leb_le; lia).
    reflexivity. }
  assert (Ej : j = h \/ j = S h \/ j = S (S h) \/ j = S (S (S h))) by lia.
  destruct Ej as [-> | [-> | [-> | ->]]]; rewrite Hc; rewrite ?orb_true_r; reflexivity.
Qed.
Lemma cntB_le w : cntB w <= N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. destruct x; cbn [cntB length]; lia. Qed.
Lemma cntC_le w : cntC w <= N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. destruct x; cbn [cntC length]; lia. Qed.
Lemma sD_NF_bnd w : NF w -> 2 * N.of_nat (length w) <= sD w <= 4 * N.of_nat (length w).
Proof. intro H. pose proof (sD_count w H). pose proof (cntB_le w). pose proof (cntC_le w). lia. Qed.
Lemma isP4_reg p : (1 <= p)%nat -> isP4 (6 * LpN p) = Some (LpN p).
Proof.
  intro Hp. unfold isP4.
  replace (6 * LpN p / 6) with (LpN p) by (rewrite N.mul_comm, N.div_mul by lia; reflexivity).
  pose proof (LpN_q p) as Eq.
  assert (E2 : 3 * LpN p + 1 = 2 ^ (2 * N.of_nat (S p))).
  { rewrite Eq, N.pow_mul_r. reflexivity. }
  rewrite E2, N.log2_pow2 by lia.
  replace (6 * LpN p =? 6 * LpN p) with true by (symmetry; apply N.eqb_refl).
  replace (N.even (2 * N.of_nat (S p))) with true by (symmetry; apply N.even_spec; exists (N.of_nat (S p)); reflexivity).
  replace (4 <=? 2 * N.of_nat (S p)) with true by (symmetry; apply N.leb_le; lia).
  rewrite N.eqb_refl. reflexivity.
Qed.
Lemma scanCZ T fuel : forall Q, Q <> 0 -> 1 <= T / Q -> T / Q < 4 ^ N.of_nat fuel ->
  (exists c, borrowC T Q fuel = Some c) \/ (borrowC T Q fuel = None /\ exists c, borrowZ T Q fuel = Some c).
Proof.
  induction fuel as [|f IH]; intros Q HQ H1 H2; [cbn in H2; lia|].
  cbn [borrowC borrowZ].
  set (X := T / Q) in *.
  assert (Hm : X mod 4 < 4) by (apply N.mod_lt; lia).
  destruct (N.eqb_spec (X mod 4) 0) as [E0|E0].
  - assert (EX : T / (4 * Q) = X / 4) by (unfold X; rewrite N.Div0.div_div, N.mul_comm; reflexivity).
    pose proof (N.Div0.div_mod X 4) as Ed. rewrite E0 in Ed.
    assert (H1' : 1 <= T / (4 * Q)) by (rewrite EX; lia).
    assert (H2' : T / (4 * Q) < 4 ^ N.of_nat f) by (rewrite EX, pow4_S in *; apply N.Div0.div_lt_upper_bound; (clear - H2 X;lia)).
    destruct (IH (4 * Q) ltac:(clear - E0 EX Ed H1 H1' HQ X;lia) H1' H2') as [[c Hc]|[Hc [c Hz]]].
    + left. exists (S c). rewrite Hc. reflexivity.
    + right. rewrite Hc, Hz. split; [reflexivity|]. exists (S c). reflexivity.
  - destruct (N.eqb_spec (X mod 4) 2) as [E2|E2].
    + left. exists O. reflexivity.
    + right. split; [reflexivity|]. exists O.
      replace ((X mod 4 =? 1) || (X mod 4 =? 3))%bool with true; [reflexivity|].
      symmetry. apply orb_true_iff. destruct (N.eqb_spec (X mod 4) 1); [left; reflexivity|].
      right. apply N.eqb_eq. lia.
Qed.
Lemma fs8_of_CZ P rho D b G : (exists r, fastStepC P rho D b G = Some r) \/ (exists r, fastStepZ P rho D b G = Some r) ->
  exists r, fastStep8 P rho D b G = Some r.
Proof.
  intro H. unfold fastStep8. destruct (fastStep P rho D b G) as [r|]; [exists r; reflexivity|].
  destruct (fastStepC P rho D b G) as [r|] eqn:E; [exists r; reflexivity|].
  destruct H as [[r Hr]|Hz]; [discriminate|exact Hz].
Qed.
Theorem fs8_some P rho D b p : (1 <= p)%nat -> InvB P rho D b -> 2 * 4 ^ N.of_nat (S p) <= 3 * rho - D ->
  (forall W', NF W' -> length W' = P -> Tv W' + 2 * 4 ^ N.of_nat (S p) = 3 * rho - D + bD b ->
     D + 2 <= sD W' + bD b -> critb8 P (Tv W') (sD W') = true) ->
  exists r, fastStep8 P rho D b (6 * LpN p) = Some r.
Proof.
  intros Hp HI HT Hcr. apply fs8_of_CZ.
  destruct p as [|j]; [lia|].
  pose proof (isP4_reg (S j) Hp) as E4.
  pose proof HI as (w & Hok & Hnf & Hlen & Hval & HsD & Hb).
  set (W := w ++ [b]) in *.
  assert (HlW : length W = P) by (unfold W; rewrite length_app; cbn; lia).
  pose proof (T_rel W) as ETW. rewrite Hval, HsD in ETW.
  pose proof (Tv_bnd W) as HTb. rewrite HlW in HTb.
  pose proof (LpN_q (S j)) as EQ.
  set (Lj := LpN (S j)) in *.
  assert (HD3 : b = pD -> 3 <= D).
  { intro Eb. rewrite <- HsD. unfold W. rewrite Eb, sD_app. cbn [sD dlt]. lia. }
  assert (HTW : forall W', NF W' -> length W' = P -> 3 * valW W' = Tv W' + sD W' ->
             (valW W' + 2 * Lj = rho /\ sD W' = Dnext b D) \/ (valW W' + 2 * Lj = rho + 1 /\ sD W' = Dnext b D + 3) ->
             Tv W' + 2 * 4 ^ N.of_nat (S (S j)) = 3 * rho - D + bD b /\
             critb8 P (Tv W') (sD W') = true).
  { intros W' Hn' Hl' ET' Hc. assert (E : Tv W' + 2 * 4 ^ N.of_nat (S (S j)) = 3 * rho - D + bD b).
    { destruct Hb as [-> | ->]; cbn [Dnext bD] in *; [|specialize (HD3 eq_refl)]; destruct Hc as [[H1 H2]|[H1 H2]]; (clear - EQ ET' ETW H1 H2 HD3 HT Hp Lj W;lia). }
    assert (ED : D + 2 <= sD W' + bD b).
    { destruct Hb as [-> | ->]; cbn [Dnext bD] in *; [|specialize (HD3 eq_refl)]; destruct Hc as [[H1 H2]|[H1 H2]]; lia. }
    split; [exact E | exact (Hcr W' Hn' Hl' E ED)]. }
  set (T := 3 * rho - D) in *.
  set (t := (T / (3 * Lj + 1)) mod 4).
  assert (Ht4 : t < 4) by (apply N.mod_lt; lia).
  assert (HC : patOK8 T (3 * Lj + 1) P = true -> exists r, fastStepC P rho D b (6 * Lj) = Some r).
  { intro Hpat.
    destruct (jump_core8 P rho D b j Lj P HI eq_refl Hpat) as (W0 & W' & _ & _ & _ & Hn' & Hl' & Hv' & Hs' & _).
    pose proof (T_rel W') as ET'.
    destruct (HTW W' Hn' Hl' ET' (or_introl (conj Hv' Hs'))) as [_ Hc8].
    unfold fastStepC. rewrite E4. cbv zeta. fold T. rewrite Hpat.
    replace (isDDp b) with true by (destruct Hb as [-> | ->]; reflexivity).
    replace (3 * (rho - 2 * Lj) - Dnext b D) with (Tv W') by (clear - EQ ET' ETW HT Hp Hs' HsD Hv' Hval Lj T W; lia). rewrite <- Hs', Hc8. eexists; reflexivity. }
  destruct ((t =? 2) || (t =? 3))%bool eqn:Ht.
  - left. apply HC. unfold patOK8. fold t. rewrite Ht. reflexivity.
  - assert (Ht1 : t <= 1) by (apply orb_false_iff in Ht as [H2 H3]; apply N.eqb_neq in H2; apply N.eqb_neq in H3; lia).
    assert (HQ : 3 * Lj + 1 <> 0) by (clear - EQ HT Hp Lj T;lia).
    assert (HX : 2 <= T / (3 * Lj + 1)) by (apply N.div_le_lower_bound; [exact HQ | rewrite EQ; (clear - HT T;lia)]).
    pose proof (N.Div0.div_mod (T / (3 * Lj + 1)) 4) as Ed. fold t in Ed.
    assert (H1 : 1 <= T / (4 * (3 * Lj + 1))) by (rewrite N.mul_comm, <- N.Div0.div_div; (clear - Ed HQ HX Hp Ht1 Lj T t;lia)).
    assert (H2 : T / (4 * (3 * Lj + 1)) < 4 ^ N.of_nat P).
    { apply (N.le_lt_trans _ (T / 4)); [apply N.div_le_compat_l; (clear - H1 HQ HX Hp Lj T; lia)|].
      apply N.Div0.div_lt_upper_bound. rewrite <- pow4_S. (clear - ETW HTb Lj T W; lia). }
    destruct (scanCZ T P (4 * (3 * Lj + 1)) ltac:((clear - H1 HQ HX Hp Lj T; lia)) H1 H2) as [[c Hc]|[HcN [c Hz]]].
    + left. apply HC. unfold patOK8. fold t. rewrite Ht.
      replace (t <=? 1) with true by (symmetry; apply N.leb_le; exact Ht1). rewrite Hc. reflexivity.
    + right.
      destruct (jump_coreZ P rho D b j Lj c P HI eq_refl Ht1 Hz) as (W0 & W' & _ & _ & _ & Hn' & Hl' & Hv' & Hs' & _).
      pose proof (T_rel W') as ET'.
      destruct (HTW W' Hn' Hl' ET' (or_intror (conj Hv' Hs'))) as [_ Hc8].
      unfold fastStepZ. rewrite E4. cbv zeta. fold T. fold t.
      replace (t <=? 1) with true by (symmetry; apply N.leb_le; exact Ht1).
      replace (isDDp b) with true by (destruct Hb as [-> | ->]; reflexivity). cbn [andb]. rewrite Hz.
      replace (3 * (rho - (2 * Lj - 1)) - (Dnext b D + 3)) with (Tv W') by (pose proof (LpN_pos (S j)); (clear - EQ ET' H Hs' Hv' Lj T; lia)).
      rewrite <- Hs', Hc8. eexists; reflexivity.
Qed.
Definition winAt (n : nat) (Dlo : N) (U : Z) : Prop :=
  exists j, (1 <= j)%nat /\ (j < n)%nat /\ 4 * N.of_nat n + 7 < 4 ^ N.of_nat j /\
            4 ^ N.of_nat j <= 256 * (Dlo + 7) /\ winOK (Z.to_N U) j = true.
Lemma winAt_critb8 n Dlo U W' : (0 <= U)%Z -> winAt n Dlo U -> NF W' -> length W' = n -> Tv W' = Z.to_N U -> Dlo <= sD W' ->
  critb8 n (Tv W') (sD W') = true.
Proof.
  intros HU (j & H1 & H2 & H3 & H4 & H5) Hn Hl ET HD.
  pose proof (sD_NF_bnd W' Hn) as Hb. rewrite Hl in Hb.
  apply (critb8_win W' n j Hn Hl H1 H2); [lia | lia | rewrite ET; exact H5].
Qed.
Local Open Scope Z_scope.
Definition pw (n : nat) : Z := 4 ^ Z.of_nat n.
Lemma pw_add a b : pw (a + b) = pw a * pw b.
Proof. unfold pw. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Lemma pw_pos n : 0 < pw n.
Proof. unfold pw. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pw_S n : pw (S n) = 4 * pw n.
Proof. unfold pw. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
Fixpoint Sz (p k : nat) : Z :=
  match k with O => 2 * pw (S p) | S k' => Sz p k' + 2 * pw (p + 1 + 2 * S k') end.
Lemma Sz_cons k : forall q, Sz q (S k) = 2 * pw (S q) + 4 * Sz (S q) k.
Proof.
  induction k as [|k IH]; intro q.
  - cbn [Sz]. replace (q + 1 + 2 * 1)%nat with (S (S (S q))) by lia. rewrite !pw_S. ring.
  - change (Sz q (S (S k))) with (Sz q (S k) + 2 * pw (q + 1 + 2 * S (S k))).
    rewrite IH. cbn [Sz]. replace (q + 1 + 2 * S (S k))%nat with (S (S q + 1 + 2 * S k)) by lia. rewrite (pw_S (S q + 1 + 2 * S k)). ring.
Qed.
Lemma Sz_closed k : forall p, 15 * Sz p k = 2 * pw (S p) * (16 ^ Z.of_nat (S k) - 1).
Proof.
  induction k as [|k IH]; intro p; cbn [Sz].
  - change (16 ^ Z.of_nat 1) with 16. ring.
  - rewrite Z.mul_add_distr_l, IH.
    replace (p + 1 + 2 * S k)%nat with (S p + 2 * S k)%nat by lia. rewrite pw_add.
    assert (E : pw (2 * S k) = 16 ^ Z.of_nat (S k)).
    { unfold pw. rewrite Nat2Z.inj_mul, Z.pow_mul_r by lia. reflexivity. }
    rewrite E. rewrite (Nat2Z.inj_succ (S k)), (Z.pow_succ_r 16 (Z.of_nat (S k))) by lia. ring.
Qed.
Lemma Sz_div p k : exists c, Sz p k = c * pw (S p).
Proof.
  induction k as [|k IH]; cbn [Sz]; [exists 2; ring|].
  destruct IH as [c Hc]. exists (c + 2 * pw (2 * S k)). rewrite Hc.
  replace (p + 1 + 2 * S k)%nat with (S p + 2 * S k)%nat by lia. rewrite pw_add. ring.
Qed.
Definition Uz (T0 : Z) (p0 k : nat) : Z := pw k * T0 - Sz (p0 - k) k.
Lemma Uz_0 T0 p0 : Uz T0 p0 0 = T0 - 2 * pw (S p0).
Proof. unfold Uz. rewrite Nat.sub_0_r. cbn [Sz]. change (pw 0) with 1%Z. ring. Qed.
Lemma Uz_step T0 p0 k : (S k <= p0)%nat -> Uz (4 * Uz T0 p0 0) (Nat.pred p0) k = Uz T0 p0 (S k).
Proof.
  intro Hk. rewrite Uz_0. unfold Uz.
  replace (Nat.pred p0 - k)%nat with (p0 - S k)%nat by lia.
  cbn [Sz]. replace (p0 - S k + 1 + 2 * S k)%nat with (S k + S p0)%nat by lia.
  rewrite pw_add, (pw_S k). ring.
Qed.
Lemma Uz_mono T0 p0 k : (S k <= p0)%nat -> Uz T0 p0 (S k) <= 4 * Uz T0 p0 k.
Proof.
  intro Hk. unfold Uz. replace (p0 - k)%nat with (S (p0 - S k)) by lia. rewrite Sz_cons, pw_S.
  pose proof (pw_pos (S (p0 - S k))). lia.
Qed.
Lemma Uz_nonneg T0 p0 M : forall k, (k <= M)%nat -> (M <= p0)%nat -> 0 <= Uz T0 p0 M -> 0 <= Uz T0 p0 k.
Proof.
  induction M as [|M IH]; intros k Hk HM H.
  - replace k with O by lia. exact H.
  - destruct (Nat.eq_dec k (S M)) as [->|Hne]; [exact H|].
    apply IH; [lia|lia|]. pose proof (Uz_mono T0 p0 M ltac:(lia)). lia.
Qed.
Local Close Scope Z_scope.
Lemma fastStep8_D P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  D + 2 <= D2 + bD b.
Proof.
  intros HI Hf. pose proof HI as (w & _ & _ & _ & _ & HsD & Hb).
  assert (HD3 : b = pD -> 3 <= D) by (intro Eb; rewrite <- HsD, Eb, sD_app; cbn [sD dlt]; lia).
  assert (Hd : forall D', (D' = Dnext b D \/ D' = Dnext b D + 3) -> D + 2 <= D' + bD b)
    by (intros D' HD; destruct Hb as [-> | ->]; cbn [Dnext bD] in *; [|specialize (HD3 eq_refl)]; lia).
  unfold fastStep8 in Hf.
  destruct (fastStep P rho D b G) as [r|] eqn:E1.
  - injection Hf as ->. unfold fastStep in E1. destruct (isP4 G); [|discriminate].
    destruct (_ && _ && _)%bool; [|discriminate]. injection E1 as _ _ <-. apply Hd; left; reflexivity.
  - destruct (fastStepC P rho D b G) as [r|] eqn:E2.
    + injection Hf as ->. unfold fastStepC in E2. destruct (isP4 G); [|discriminate].
      destruct (_ && _ && _)%bool; [|discriminate]. injection E2 as _ _ <-. apply Hd; left; reflexivity.
    + unfold fastStepZ in Hf. destruct (isP4 G); [|discriminate]. destruct (_ && _)%bool; [|discriminate].
      destruct (borrowZ _ _ _); [|discriminate]. destruct (critb8 _ _ _); [|discriminate].
      injection Hf as _ _ <-. apply Hd; right; reflexivity.
Qed.
Theorem fsRun_regW M : forall P rho D b p0 Dlo, InvB P rho D b -> (M <= p0)%nat -> 2 * 4 ^ N.of_nat (S p0) <= 3 * rho - D ->
  Dlo + bD b <= D + 2 ->
  (forall k, (k < M)%nat -> winAt (P + k) Dlo (Uz (Z.of_N (3 * rho - D + bD b)) p0 k)) ->
  (0 <= Uz (Z.of_N (3 * rho - D + bD b)) p0 (M - 1))%Z ->
  exists k rho' D', fsRun P rho D b (regGaps p0 M) = Some (k, rho', D').
Proof.
  induction M as [|M IH]; intros P rho D b p0 Dlo HI HM HT HDl Hw HU; [exists 0, rho, D; reflexivity|].
  set (T0 := Z.of_N (3 * rho - D + bD b)) in *. replace (S M - 1)%nat with M in HU by lia.
  assert (HU0 : (0 <= Uz T0 p0 0)%Z) by (apply (Uz_nonneg _ _ M); lia).
  assert (Hp : (1 <= p0)%nat) by lia.
  destruct (fs8_some P rho D b p0 Hp HI HT) as [[[k1 rho2] D2] Hf].
  { intros W' Hn Hl ET ED. specialize (Hw O ltac:(lia)). rewrite Nat.add_0_r in Hw.
    apply (winAt_critb8 P Dlo (Uz T0 p0 0) W' HU0 Hw Hn Hl); [|lia].
    pose proof HU0 as HU0'. rewrite Uz_0 in HU0' |- *. unfold T0, pw in *.
    apply N2Z.inj. rewrite Z2N.id by exact HU0'.
    rewrite <- ET. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. lia. }
  destruct (fastStep8_T _ _ _ _ _ _ _ _ HI Hf) as (_ & _ & _ & ET2).
  destruct (fastStep8_ok P true rho D b _ 0 k1 rho2 D2 HI Hf) as [_ HI2].
  pose proof (fastStep8_D _ _ _ _ _ _ _ _ HI Hf) as HD2.
  assert (EG : 6 * LpN p0 + 2 = 2 * 4 ^ N.of_nat (S p0)) by (pose proof (LpN_q p0); lia).
  rewrite EG in ET2.
  assert (ET2z : Z.of_N (3 * rho2 - D2 + bD pDp) = (4 * Uz T0 p0 0)%Z).
  { rewrite Uz_0. cbn [bD]. rewrite N.add_0_r, ET2. unfold T0, pw.
    rewrite N2Z.inj_mul, N2Z.inj_sub.
    - rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity.
    - rewrite Uz_0 in HU0. unfold pw, T0 in HU0. apply N2Z.inj_le. rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. lia. }
  cbn [regGaps fsRun]. rewrite Hf.
  destruct M as [|M].
  { cbn [regGaps fsRun]. exists (k1 + 0), rho2, D2. reflexivity. }
  destruct (IH (S P) rho2 D2 pDp (Nat.pred p0) Dlo HI2 ltac:(lia)) as (k & rho' & D' & Hr).
  -
    assert (H1 : (0 <= Uz T0 p0 1)%Z) by (apply (Uz_nonneg _ _ (S M)); lia).
    rewrite <- (Uz_step T0 p0 0) in H1 by lia. rewrite (Uz_0 (4 * Uz T0 p0 0)) in H1. unfold pw in H1.
    rewrite <- ET2z in H1. cbn [bD] in H1. rewrite N.add_0_r in H1.
    apply N2Z.inj_le. rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2%Z. change (Z.of_N 4) with 4%Z. lia.
  - cbn [bD]. lia.
  - intros k Hk. rewrite ET2z, Uz_step by lia. replace (S P + k)%nat with (P + S k)%nat by lia. apply Hw. lia.
  - rewrite ET2z, Uz_step by lia. replace (S (S M - 1))%nat with (S M) by lia. exact HU.
  - rewrite Hr. exists (k1 + k), rho', D'. reflexivity.
Qed.
Local Open Scope Z_scope.
Definition SzC (p k : nat) : Z := 2 * pw (S p) * ((16 ^ Z.of_nat (S k) - 1) / 15).
Lemma SzC_eq p k : SzC p k = Sz p k.
Proof.
  pose proof (Sz_closed k p) as H. unfold SzC.
  assert (D : (16 ^ Z.of_nat (S k) - 1) mod 15 = 0).
  { clear. induction (S k) as [|m IH]; [reflexivity|].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (16 * 16 ^ Z.of_nat m - 1) with ((16 ^ Z.of_nat m - 1) + 15 * 16 ^ Z.of_nat m) by ring.
    rewrite Z.add_mod, IH, Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  apply Z.mod_divide in D; [|lia]. destruct D as [q Hq]. rewrite Hq, Z.div_mul by lia.
  rewrite Hq in H. lia.
Qed.
Definition UzC (T0 : Z) (p0 k : nat) : Z := pw k * T0 - SzC (p0 - k) k.
Lemma UzC_eq T0 p0 k : UzC T0 p0 k = Uz T0 p0 k.
Proof. unfold UzC, Uz. rewrite SzC_eq. reflexivity. Qed.
Lemma Sz_congr J q k : (J <= k)%nat -> exists c, Sz q k = Sz q J + c * pw J.
Proof.
  intro H. induction k as [|k IH].
  - replace J with O by lia. exists 0. ring.
  - destruct (Nat.eq_dec J (S k)) as [->|Hne]; [exists 0; ring|].
    destruct (IH ltac:(lia)) as [c Hc]. cbn [Sz]. rewrite Hc.
    exists (c + 2 * pw (q + 1 + 2 * S k - J)).
    replace (pw (q + 1 + 2 * S k)) with (pw (q + 1 + 2 * S k - J) * pw J) by (rewrite <- pw_add; f_equal; lia). ring.
Qed.
Definition vwin (p J : nat) : Z := (- Sz p J) mod pw J.
Lemma Uz_far T0 p0 k J : (J <= k)%nat -> Uz T0 p0 k mod pw J = vwin (p0 - k) J.
Proof.
  intro H. unfold Uz, vwin. destruct (Sz_congr J (p0 - k) k H) as [c Hc]. rewrite Hc.
  replace (pw k * T0 - (Sz (p0 - k) J + c * pw J)) with (- Sz (p0 - k) J + (pw (k - J) * T0 - c) * pw J)
    by (replace (pw k) with (pw (k - J) * pw J) by (rewrite <- pw_add; f_equal; lia); ring).
  apply Z_mod_plus_full.
Qed.
Lemma vwin_zero p J : (J <= S p)%nat -> vwin p J = 0.
Proof.
  intro H. unfold vwin. destruct (Sz_div p J) as [c Hc]. rewrite Hc.
  replace (pw (S p)) with (pw (S p - J) * pw J) by (rewrite <- pw_add; f_equal; lia).
  replace (- (c * (pw (S p - J) * pw J))) with ((- c * pw (S p - J)) * pw J) by ring.
  apply Z_mod_mult.
Qed.
Local Close Scope Z_scope.
Definition jl (n : nat) : nat := N.to_nat (N.log2 (4 * N.of_nat n + 7) / 2 + 1).
Lemma jl_mono n n' : (n <= n')%nat -> (jl n <= jl n')%nat.
Proof.
  intro H. unfold jl.
  assert (N.log2 (4 * N.of_nat n + 7) <= N.log2 (4 * N.of_nat n' + 7)) by (apply N.log2_le_mono; lia).
  assert (N.log2 (4 * N.of_nat n + 7) / 2 <= N.log2 (4 * N.of_nat n' + 7) / 2) by (apply N.Div0.div_le_mono; lia).
  lia.
Qed.
Definition jlo (P M : nat) : nat := jl (P + M).
Definition Jw (P M : nat) : nat := (jlo P M + 4)%nat.
Definition validJ (nlo nhi : nat) (Dlo : N) (j : nat) : bool :=
  (Nat.leb 1 j && Nat.ltb j nlo && (4 * N.of_nat nhi + 7 <? 4 ^ N.of_nat j) &&
   (4 ^ N.of_nat j <=? 256 * (Dlo + 7)))%bool.
Definition winAny (nlo nhi : nat) (Dlo : N) (u : N) : bool :=
  existsb (fun j => validJ nlo nhi Dlo j && winOK u j) [jl nhi; S (jl nhi); S (S (jl nhi)); S (S (S (jl nhi)))].
Lemma winAny_at P M nlo nhi Dlo U V : winAny nlo nhi Dlo (Z.to_N V) = true -> (nhi <= P + M)%nat -> (0 <= U)%Z -> (0 <= V)%Z ->
  (U mod pw (Jw P M) = V mod pw (Jw P M))%Z -> forall n, (nlo <= n <= nhi)%nat -> winAt n Dlo U.
Proof.
  intros Hw Hhi HU HV Em n Hn. unfold winAny in Hw. apply existsb_exists in Hw as (j & Hin & Hj).
  apply andb_prop in Hj as [Hv Hok].
  assert (HjJ : (j < Jw P M)%nat) by (pose proof (jl_mono _ _ Hhi); unfold Jw, jlo; cbn in Hin; (clear - Em H Hin;lia)).
  unfold validJ in Hv. repeat (apply andb_prop in Hv as [Hv ?]).
  apply Nat.leb_le in Hv. match goal with H : Nat.ltb _ _ = true |- _ => apply Nat.ltb_lt in H end.
  repeat match goal with H : (_ <? _) = true |- _ => apply N.ltb_lt in H | H : (_ <=? _) = true |- _ => apply N.leb_le in H end.
  exists j. split; [lia|]. split; [(clear - H1 Hn;lia)|]. split; [lia|]. split; [lia|].
  assert (Ep : Z.to_N (pw (Jw P M)) = 4 ^ N.of_nat (Jw P M)).
  { unfold pw. rewrite <- nat_N_Z. rewrite Z2N.inj_pow by lia. rewrite N2Z.id. reflexivity. }
  rewrite <- (winOK_mod _ j (Jw P M) HjJ). rewrite <- (winOK_mod (Z.to_N V) j (Jw P M) HjJ) in Hok.
  rewrite <- Ep, <- !Z2N.inj_mod in * by (try (clear - Ep HU HV;lia); apply pw_pos).
  rewrite Em. exact Hok.
Qed.
Definition trainChk (P : nat) (T0 D : N) (b : ps) (p0 M : nat) : bool :=
  let T0' := Z.of_N (T0 + bD b) in
  let Dlo := D + 2 - bD b in
  let J := Jw P M in
  (Nat.leb 1 M && Nat.leb M p0 && (2 * 4 ^ N.of_nat (S p0) <=? T0) && (0 <=? UzC T0' p0 (M - 1))%Z &&
   forallb (fun k => winAny (P + k) (P + k) Dlo (Z.to_N (UzC T0' p0 k))) (seq 0 (Nat.min M J)) &&
   (if Nat.leb M J then true else
      winAny P (P + M) Dlo 0 && forallb (fun p => winAny P (P + M) Dlo (Z.to_N (vwin p J)))
                                    (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1)))))%bool.
Theorem trainChk_sound P rho D b p0 M : InvB P rho D b -> trainChk P (3 * rho - D) D b p0 M = true ->
  (1 <= M <= p0)%nat /\ exists k rho' D', fsRun P rho D b (regGaps p0 M) = Some (k, rho', D').
Proof.
  intros HI H. unfold trainChk in H.
  set (T0 := Z.of_N (3 * rho - D + bD b)) in H.
  set (J := Jw P M) in H.
  apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.leb_le in H2. apply N.leb_le in H3. apply Z.leb_le in H4.
  rewrite UzC_eq in H4. split; [lia|].
  assert (Hnn : forall k, (k < M)%nat -> (0 <= Uz T0 p0 k)%Z) by (intros k Hk; apply (Uz_nonneg _ _ (M - 1)); lia).
  assert (HDl : D + 2 - bD b + bD b <= D + 2).
  { pose proof HI as (w & _ & _ & _ & _ & HsD & Hb). destruct Hb as [-> | ->]; cbn [bD]; [lia|].
    rewrite <- HsD, sD_app. cbn [sD dlt]. lia. }
  apply (fsRun_regW M P rho D b p0 (D + 2 - bD b) HI H2 H3 HDl); [|exact H4].
  intros k Hk. fold T0.
  destruct (Nat.lt_ge_cases k J) as [HkJ|HkJ].
  - rewrite forallb_forall in H5. specialize (H5 k (proj2 (in_seq _ _ _) (conj (Nat.le_0_l k) (Nat.min_glb_lt M J k Hk HkJ)))). cbv beta in H5.
    rewrite UzC_eq in H5.
    exact (winAny_at P M (P + k) (P + k) _ _ _ H5 ltac:(lia) (Hnn k Hk) (Hnn k Hk) eq_refl (P + k) ltac:(lia)).
  - destruct (Nat.leb_spec M J) as [|HMJ]; [lia|]. apply andb_prop in H6 as [H0 H6].
    pose proof (Uz_far T0 p0 k J HkJ) as Ef.
    assert (Hv0 : (0 <= vwin (p0 - k) J)%Z) by (unfold vwin; apply Z.mod_pos_bound, pw_pos).
    destruct (Nat.le_gt_cases (p0 - k) J) as [Hp|Hp].
    + assert (Hin : In (p0 - k)%nat (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1)))).
      { apply in_seq. destruct (Nat.min_spec (p0 - J) J) as [[_ Emin]|[_ Emin]]; rewrite Emin; (first [clear - Emin H1 H2 H3 HMJ Hk HkJ Hp J T0; lia | clear - Emin H1 H2 H3 HMJ Hk HkJ J T0; lia | clear - Emin H2 H3 HMJ Hk HkJ Hp J T0; lia | lia]). }
      rewrite forallb_forall in H6. specialize (H6 (p0 - k)%nat Hin). cbv beta in H6.
      apply (winAny_at P M P (P + M) _ _ _ H6 ltac:(lia) (Hnn k Hk) Hv0); [|lia].
      fold J. rewrite Ef. unfold vwin. rewrite Z.mod_mod by (pose proof (pw_pos J); lia). reflexivity.
    + rewrite vwin_zero in Ef by lia.
      apply (winAny_at P M P (P + M) _ _ 0%Z H0 ltac:(lia) (Hnn k Hk) ltac:(lia)); [|lia].
      fold J. rewrite Ef. reflexivity.
Qed.
