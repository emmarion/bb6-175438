From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d44_partial lin3e0_fastphi lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e17_word lin3e17_val lin3e17_law lin3e19_can lin3m2_ahalf lin3e22_climb lin3e22_aend.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition winA (p k0 jw : nat) (x : N) : bool :=
  Nat.leb 2 k0 && Nat.leb k0 jw && Nat.leb (2 * k0 + jw) p && (4 * N.of_nat (2 * p + 1) + 7 <=? p4 k0)
  && (x mod 4 =? 0) && negb ((x / p4 jw) mod 4 =? 3) && okb (lowW x jw).
Lemma winA_ok p k0 jw x : winA p k0 jw x = true ->
  (2 <= k0)%nat /\ (k0 <= jw)%nat /\ (2 * k0 + jw <= p)%nat /\ 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 /\
  x mod 4 = 0 /\ (x / p4 jw) mod 4 <> 3 /\ okW (lowW x jw).
Proof.
  unfold winA. intro H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : negb _ = true |- _ => apply negb_true_iff in H; apply N.eqb_neq in H
  end.
  repeat split; try assumption. apply okb_ok. assumption.
Qed.
Lemma mod4_p4 Y j : (Y mod p4 (S j)) mod 4 = Y mod 4.
Proof. rewrite pow4_S, N.Div0.mod_mul_r, N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod. Qed.
Lemma winA_mod p k0 jw x x' : x' mod p4 (S jw) = x mod p4 (S jw) -> winA p k0 jw x' = winA p k0 jw x.
Proof.
  intro E. unfold winA.
  assert (E4 : x' mod 4 = x mod 4) by (rewrite <- (mod4_p4 x' jw), <- (mod4_p4 x jw), E; reflexivity).
  assert (Ed : (x' / p4 jw) mod 4 = (x / p4 jw) mod 4).
  { pose proof (p4_pos jw) as Hp.
    rewrite <- (lin3r20_jumpc.mod_mul_div x' (p4 jw) 4), <- (lin3r20_jumpc.mod_mul_div x (p4 jw) 4) by lia.
    replace (p4 jw * 4) with (p4 (S jw)) by (rewrite pow4_S; lia). rewrite E. reflexivity. }
  assert (El : lowW x' jw = lowW x jw) by (rewrite lin3r20_jumpc.lowW_mod, E, <- lin3r20_jumpc.lowW_mod; reflexivity).
  rewrite E4, Ed, El. reflexivity.
Qed.
Definition wFresh (P : nat) : list ps := blkN P (LpN P - 3).
Lemma hc_dts q : map N.to_nat (dtsN (S q)) = lin3d32_climb.hc q.
Proof.
  induction q as [|q IH]; [reflexivity|].
  change (dtsN (S (S q))) with (6 * lin3e0_fastphi.LpF (S q) :: dtsN (S q)).
  change (lin3d32_climb.hc (S q)) with ((6 * Lp (S q))%nat :: lin3d32_climb.hc q).
  cbn [map]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq. f_equal. lia.
Qed.
Lemma fresh_reg P : (1 <= P)%nat ->
  enc (phiO P (lin3d44_partial.fresh P)) = reg true (wFresh P) /\
  okG (wFresh P) /\ length (wFresh P) = P /\ 1 <= idx (wFresh P).
Proof.
  intro HP. unfold wFresh.
  assert (HL : 5 <= LpN P) by (destruct P as [|P]; [lia|]; rewrite LpN_S; pose proof (LpN_pos P); lia).
  assert (Hr : LpN P - 3 < LpN P) by lia.
  assert (Hw : okG (blkN P (LpN P - 3))) by (apply blk_okG; exact Hr).
  assert (Lw : length (blkN P (LpN P - 3)) = P) by apply blkN_length.
  assert (Iw : idx (blkN P (LpN P - 3)) = LpN P - 3) by (apply idx_blkN; exact Hr).
  split; [|split; [exact Hw | split; [exact Lw | lia]]].
  destruct (reg_phi P true _ Hw Lw ltac:(lia)) as [E1 _]. rewrite Iw in E1.
  assert (Est : stOf P true (LpN P - 3) = 2 * LpN P - 2).
  { unfold stOf, offR. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
  rewrite Est in E1. rewrite (proj1 (phiFN_O P (2 * LpN P - 2))) in E1. rewrite <- E1.
  unfold lin3d44_partial.fresh. f_equal. f_equal. rewrite LpN_eq. lia.
Qed.
Definition EvEOf (p : nat) (x : N) : Z :=
  ((7936 * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * Z.of_N (x + 2 * p4 (S p)) - 76) / 15)%Z.
Definition aOf (p : nat) (x G : N) : Z :=
  (EvEOf p x + 2 + Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + Z.of_N (qK (p - 1)) + 4 * Z.of_nat p + 24)%Z.
Definition lifeOf (p : nat) (x : N) : Z :=
  (EvEOf p x + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gB (2 * p + 4) 0))%Z.
Definition gOf (p : nat) (x g : N) : Z := (Z.of_N g - 4 - lifeOf p x - Z.of_nat (cOv (2 * p + 4)))%Z.
Definition FreshRun (p : nat) (x G g : N) : Prop := forall l K rr,
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = aOf p x G)%Z /\
    cfgR (ls l K) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
         (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE))))
         (WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x g)) *> rr).
Lemma fresh_of p x G g : (1 <= p)%nat ->
  (forall l rr, AEndOut p true (wFresh (S p)) G 2 g l rr) ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z -> (0 <= gOf p x g)%Z -> FreshRun p x G g.
Proof.
  intros Hp HA ET Hroom l K rr.
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & H1).
  pose proof (e22_ovf_of p x true (wFresh (S p)) G 2 g l K rr Hp Hw Lw (HA (ls l K) rr) ET) as H.
  cbv zeta in H. change (Z.of_nat (hdd true)) with 0%Z in H. change (256 * (30 * (0 + 1) + 1))%Z with 7936%Z in H.
  fold (EvEOf p x) in H. unfold gOf, lifeOf in Hroom |- *. unfold aOf.
  destruct (H ltac:(lia)) as (rho & nE & Ea & R).
  exists rho, nE. split; [rewrite Ea; change (Z.of_nat 2) with 2%Z; lia|].
  rewrite ER. replace (lin3d32_climb.hc (p - 1)) with (map N.to_nat (dtsN p))
    by (replace p with (S (p - 1)) at 1 by lia; apply hc_dts).
  exact R.
Qed.
Theorem e22_fresh p k0 jw x G g : winA p k0 jw x = true -> x < 2 * p4 (S p) -> 6 <= G -> 4100 <= g ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z ->
  (0 <= gOf p x g)%Z -> FreshRun p x G g.
Proof.
  intros HW Hxlt HG Hg ET Hroom.
  destruct (winA_ok _ _ _ _ HW) as (Hk0 & Hkj & Hp & Hsz & Hx4 & Hdj & Hwj).
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & H1).
  apply fresh_of; [lia | | exact ET | exact Hroom].
  intros l rr. exact (e22_aend p k0 jw x Hk0 Hkj Hp Hsz Hx4 Hxlt Hdj true _ G 2 g l rr Hwj Hw Lw H1 HG Hg ET).
Qed.
Definition win0 (p k0 jw : nat) (x : N) : bool :=
  Nat.leb 2 k0 && Nat.leb k0 jw && Nat.leb (2 * k0 + jw) p && (4 * N.of_nat (2 * p + 1) + 7 <=? p4 k0)
  && (x mod 4 =? 0) && negb ((x / p4 jw) mod 4 =? 3) && okb (lowW (4 * x) (jw + 1))
  && match rev (lowW x jw) with
     | pA :: pB :: rw1 =>
         match lin3e15_cross.okGS (rev rw1 ++ [pA; pDp]) with Some (_, sl) => N.of_nat (S p) <=? sl | None => false end
     | _ => false
     end.
Theorem e22_fresh0 p k0 jw x G g : win0 p k0 jw x = true -> x < 2 * p4 (S p) -> 6 <= G -> 4100 <= g ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z ->
  (0 <= gOf p x g)%Z -> FreshRun p x G g.
Proof.
  unfold win0. intros HW Hxlt HG Hg ET Hroom.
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
  destruct (fresh_reg (S p) ltac:(lia)) as (ERg & Hw & Lw & H1).
  apply fresh_of; [lia | | exact ET | exact Hroom].
  intros l rr.
  exact (e22_aend0 p k0 jw x H1' H2 H3 H4 H5 Hxlt H6 true _ G 2 g l rr (rev rw1) l0 sl0 H7 EW EK H8 Hw Lw H1 HG Hg ET).
Qed.
Section Orbit.
Variables (x0 D : N).
Hypothesis HD : D <= 15 * x0.
Fixpoint xs (j : nat) : N := match j with O => x0 | S j' => 16 * xs j' - D end.
Lemma xs_inv j : 15 * xs j = D + 16 ^ N.of_nat j * (15 * x0 - D).
Proof.
  induction j as [|j IH]; [cbn [xs N.of_nat]; rewrite N.pow_0_r; lia|].
  cbn [xs]. rewrite Nat2N.inj_succ, N.pow_succ_r'. set (a := 16 ^ N.of_nat j) in *. set (d := 15 * x0 - D) in *.
  set (ad := a * d) in *. replace (16 * a * d) with (16 * ad) by (unfold ad; lia). lia.
Qed.
Lemma xs_step j : xs (S j) = xs j + 16 ^ N.of_nat j * (15 * x0 - D).
Proof. pose proof (xs_inv j) as E. cbn [xs]. set (ad := 16 ^ N.of_nat j * (15 * x0 - D)) in *. lia. Qed.
Lemma xs_cong j0 j : exists q, xs (j0 + j) = xs j0 + 16 ^ N.of_nat j0 * q.
Proof.
  induction j as [|j [q IH]]; [exists 0; rewrite Nat.add_0_r; lia|].
  exists (q + 16 ^ N.of_nat j * (15 * x0 - D)). rewrite Nat.add_succ_r, xs_step, IH.
  rewrite Nat2N.inj_add, N.pow_add_r. lia.
Qed.
Theorem winA_orbit p k0 jw j0 j : (S jw <= 2 * j0)%nat -> winA p k0 jw (xs (j0 + j)) = winA p k0 jw (xs j0).
Proof.
  intro H. apply winA_mod. destruct (xs_cong j0 j) as [q ->].
  assert (E : 16 ^ N.of_nat j0 = p4 (S jw) * p4 (2 * j0 - S jw)).
  { rewrite <- p4_add. replace (S jw + (2 * j0 - S jw))%nat with (2 * j0)%nat by lia.
    rewrite Nat2N.inj_mul, N.pow_mul_r. reflexivity. }
  rewrite E. replace (p4 (S jw) * p4 (2 * j0 - S jw) * q) with (p4 (2 * j0 - S jw) * q * p4 (S jw)) by lia.
  apply N.Div0.mod_add.
Qed.
Theorem e22_cycle p k0 jw j0 j G g : (S jw <= 2 * j0)%nat -> winA p k0 jw (xs j0) = true ->
  let x := xs (j0 + j) in
  x < 2 * p4 (S p) -> 6 <= G -> 4100 <= g ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)))%Z -> (0 <= gOf p x g)%Z -> FreshRun p x G g.
Proof.
  intros Hj HW x. apply (e22_fresh p k0 jw). unfold x. rewrite (winA_orbit p k0 jw j0 j Hj). exact HW.
Qed.
End Orbit.
Lemma p16_mod p : exists m, (16 ^ Z.of_nat p = 15 * m + 1)%Z.
Proof.
  induction p as [|p [m IH]]; [exists 0%Z; reflexivity|].
  exists (16 * m + 1)%Z. rewrite Nat2Z.inj_succ, Z.pow_succ_r, IH by lia. ring.
Qed.
Lemma EvEOf_15 p x : (15 * EvEOf p x = 7936 * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * Z.of_N (x + 2 * p4 (S p)) - 76)%Z.
Proof.
  unfold EvEOf. set (A := (7936 * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * Z.of_N (x + 2 * p4 (S p)) - 76)%Z).
  destruct (p16_mod p) as [m Em].
  assert (EA : A = ((4096 * m + 268 - 32 * (4 ^ Z.of_nat p * Z.of_N x)) * 15)%Z).
  { unfold A. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2%Z. change (Z.of_N 4) with 4%Z.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. pose proof (p16 p) as E2. rewrite Em in E2.
    set (a := (4 ^ Z.of_nat p)%Z) in *.
    replace (480 * a * (Z.of_N x + 2 * (4 * a)))%Z with (480 * (a * Z.of_N x) + 3840 * (a * a))%Z by ring.
    rewrite Em, <- E2. ring. }
  rewrite EA, Z.div_mul by lia. ring.
Qed.
