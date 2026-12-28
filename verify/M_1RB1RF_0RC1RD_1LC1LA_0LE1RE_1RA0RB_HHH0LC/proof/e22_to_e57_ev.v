(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb d27_to_s14_ffast
 e0_to_e0_fastphi e15_to_e17_bval e22_aend_to_aend e9_to_e16_pi m3_to_s6_dd r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e22_fam.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit
 lin3e15_psi lin3e15_cross lin3e17_word lin3e17_val lin3e17_law lin3e19_can lin3m2_ahalf lin3e22_climb lin3e22_aend.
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
    rewrite <- (lin3r20_jumpc.mod_mul_div x' (p4 jw) 4), <- (lin3r20_jumpc.mod_mul_div x (p4 jw) 4) by (clear - Hp;lia).
    replace (p4 jw * 4) with (p4 (S jw)) by (rewrite pow4_S; (clear;lia)). rewrite E. reflexivity. }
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
  apply fresh_of; [(clear - HG Hdj Hk0 Hkj Hp;lia) | | exact ET | exact Hroom].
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
  apply fresh_of; [(clear - H1' H2 H3 H6 HG;lia) | | exact ET | exact Hroom].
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
End lin3e22_fam.

Module lin3e22_chk.
Import lin3b1_jump lin3r20_round lin3s7_blk lin3e15_psi lin3e17_law lin3e22_climb lin3e22_fam.
Local Open Scope N_scope.
Record lev := { EvF : Z; cwF : N; qKv : N; gBv : N; cOvv : N }.
Definition kOK (p : nat) (K : lev) : bool :=
  let wf := blkFast (S p) (lin3e0_fastphi.LpF (S p) - 3) in
  (Ev wf =? EvF K)%Z && (cellsW wf =? cwF K) &&
  (3 * Z.of_N (qKv K) =? 2 * 4 ^ Z.of_nat (S p) - 32 - 6 * Z.of_nat (p - 1))%Z &&
  (cellsW (blkFast (2 * p + 4) 0) =? gBv K) && (N.of_nat (lin3m3_ovf.cOvN (2 * p + 4)) =? cOvv K).
Definition EvEK (p : nat) (x : N) : Z :=
  ((7936 * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * Z.of_N (x + 2 * p4 (S p)) - 76) / 15)%Z.
Definition aK (p : nat) (K : lev) (x G : N) : Z :=
  (EvEK p x + 2 + Z.of_N (cwF K) + Z.of_N G + Z.of_N (qKv K) + 4 * Z.of_nat p + 24)%Z.
Definition gK (p : nat) (K : lev) (x g : N) : Z :=
  (Z.of_N g - 4 - (EvEK p x + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gBv K)) - Z.of_N (cOvv K))%Z.
Lemma kOK_ok p K : kOK p K = true ->
  Ev (wFresh (S p)) = EvF K /\ (forall x G, aOf p x G = aK p K x G) /\ (forall x g, gOf p x g = gK p K x g).
Proof.
  unfold kOK. cbv zeta. rewrite !blkFast_eq, lin3e0_fastphi.LpF_eq. fold (wFresh (S p)). fold (gB (2 * p + 4) 0).
  intro H. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.eqb_eq in H1. apply N.eqb_eq in H2. apply Z.eqb_eq in H3. apply N.eqb_eq in H4. apply N.eqb_eq in H5. rewrite lin3m3_ovf.cOvN_eq in H5.
  split; [assumption|].
  assert (EQ : qK (p - 1) = qKv K).
  { pose proof (qK_closed (p - 1)) as E. destruct p as [|p].
    - change (Z.of_nat 1) with 1%Z in H3. change (Z.of_nat (0 - 1)) with 0%Z in H3. rewrite Z.pow_1_r in H3. lia.
    - replace (S p - 1)%nat with p in * by lia. lia. }
  split.
  - intros x G. unfold aOf, aK, EvEOf, EvEK. rewrite EQ. lia.
  - intros x g. unfold gOf, gK, lifeOf, EvEOf, EvEK. lia.
Qed.
End lin3e22_chk.

Module lin3e22_stop.
Import lin3s7_blk lin3e15_psi lin3e19_can lin3e22_climb lin3e22_aend lin3e22_fam.
Local Open Scope N_scope.
Definition cKap (k : nat) : N := 348 + 120 * p4 k.
Definition DKap (k : nat) : N := 80 * p4 k - 8.
Definition x0Kap (k : nat) : N := (68 + 40 * p4 k) / 3.
Lemma p4_mod3 k : exists m, p4 k = 3 * m + 1.
Proof.
  induction k as [|k [m IH]]; [exists 0; reflexivity|]. exists (4 * m + 1). rewrite pow4_S, IH. lia.
Qed.
Lemma x0Kap_15 k : 15 * x0Kap k = cKap k + DKap k.
Proof.
  unfold x0Kap, cKap, DKap. destruct (p4_mod3 k) as [m ->].
  replace (68 + 40 * (3 * m + 1)) with ((36 + 40 * m) * 3) by lia. rewrite N.div_mul by lia. lia.
Qed.
Lemma DKap_le k : DKap k <= 15 * x0Kap k.
Proof. rewrite x0Kap_15. lia. Qed.
Theorem xs_closed k j : 15 * xs (x0Kap k) (DKap k) j = cKap k * 16 ^ N.of_nat j + DKap k.
Proof.
  rewrite (xs_inv _ _ (DKap_le k) j), x0Kap_15. replace (cKap k + DKap k - DKap k) with (cKap k) by lia. lia.
Qed.
Lemma p16_p4 j : 16 ^ N.of_nat j = p4 (2 * j).
Proof. rewrite Nat2N.inj_mul, N.pow_mul_r. reflexivity. Qed.
Theorem stop_iff k P j : (1 <= k)%nat -> (k + 2 <= P)%nat ->
  (xs (x0Kap k) (DKap k) j < 2 * p4 P <-> (2 * j + k + 2 <= P)%nat).
Proof.
  intros Hk HP. pose proof (xs_closed k j) as E. rewrite p16_p4 in E.
  set (X := xs (x0Kap k) (DKap k) j) in *. clearbody X. unfold cKap, DKap in E.
  assert (EKJ : p4 k * p4 (2 * j) = p4 (k + 2 * j)) by (rewrite p4_add; reflexivity).
  split.
  - intro Hlt. destruct (Nat.le_gt_cases (2 * j + k + 2) P) as [|Hgt]; [assumption|exfalso].
    pose proof (p4_le P (S (k + 2 * j)) ltac:(lia)) as B. rewrite pow4_S in B.
    lia.
  - intro Hle.
    assert (EP : p4 P = 16 * p4 (P - 2)).
    { replace P with (S (S (P - 2))) at 1 by lia. rewrite !pow4_S. lia. }
    pose proof (p4_le (k + 2 * j) (P - 2) ltac:(lia)) as B1.
    pose proof (p4_le (S (2 * j)) (P - 2) ltac:(lia)) as B2. rewrite pow4_S in B2.
    pose proof (p4_le k (P - 2) ltac:(lia)) as B3.
    lia.
Qed.
Definition winsB (p k0 jw kap j0 : nat) : bool :=
  win0 p k0 jw (x0Kap kap) &&
  forallb (fun i => winA p k0 jw (xs (x0Kap kap) (DKap kap) i)) (seq 1 j0) && Nat.leb (S jw) (2 * j0).
Theorem counter_all p k0 jw kap j0 : winsB p k0 jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  forall j, (2 * j + kap + 2 <= S p)%nat -> forall G g, 6 <= G -> 4100 <= g ->
  (Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (xs (x0Kap kap) (DKap kap) j + 2 * p4 (S p)))%Z ->
  (0 <= gOf p (xs (x0Kap kap) (DKap kap) j) g)%Z -> FreshRun p (xs (x0Kap kap) (DKap kap) j) G g.
Proof.
  unfold winsB. intros HB Hk HP j Hj G g HG Hg ET Hroom.
  apply andb_prop in HB as [HB H3]. apply andb_prop in HB as [H1 H2]. apply Nat.leb_le in H3.
  rewrite forallb_forall in H2.
  pose proof (proj2 (stop_iff kap (S p) j Hk HP) Hj) as Hxlt.
  destruct j as [|j].
  - exact (e22_fresh0 p k0 jw _ G g H1 Hxlt HG Hg ET Hroom).
  - destruct (Nat.le_gt_cases (S j) j0) as [Hle|Hgt].
    + apply (e22_fresh p k0 jw _ G g); try assumption. apply H2. apply in_seq. lia.
    + replace (S j) with (j0 + (S j - j0))%nat in * by lia.
      apply (e22_cycle (x0Kap kap) (DKap kap) (DKap_le kap) p k0 jw j0 (S j - j0) G g H3); try assumption.
      apply H2. apply in_seq. destruct j0; [lia|]. lia.
Qed.
End lin3e22_stop.

Module lin3e23_body.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd
 lin3d24_leftend lin3d38_level0 lin3m2_ahalf lin3e22_fam.
Fixpoint retS (K : list nat) (v : side) : side :=
  match K with [] => v | t :: K' => retS K' ([S0]^^(t - 2) *> [S1;S1;S1] *> v) end.
Lemma retS_app A : forall B v, retS (A ++ B) v = retS B (retS A v).
Proof. induction A as [|t A IH]; intros B v; [reflexivity|]. cbn [app retS]. apply IH. Qed.
Lemma startsPO_wstep t W : lin3w_wipe.startsPO' (wstep t W) = true.
Proof. unfold wstep. destruct (t - 2); reflexivity. Qed.
Lemma retS_fw K : forall W r, Forall (le 2) K -> lin3w_wipe.startsPO' W = true ->
  rs (tl0 (lin3w_episodes.fw K W)) r = retS K (rs (tl0 W) r).
Proof.
  induction K as [|t K IH]; intros W r HF HW; [reflexivity|].
  inversion HF as [|x y Ht HF']; subst.
  change (lin3w_episodes.fw (t :: K) W) with (lin3w_episodes.fw K (wstep t W)).
  rewrite IH by (try assumption; apply startsPO_wstep).
  rewrite lin3s3_ret.rs_tl0_wstep by assumption. reflexivity.
Qed.
Fixpoint gtr (Ms : list nat) (v : side) : side :=
  match Ms with [] => v | m :: Ms' => [S0]^^(S m) *> mk6 *> gtr Ms' v end.
Lemma retS_dstk Ms : forall v, retS (dstk Ms) v = gtr Ms v.
Proof.
  induction Ms as [|m Ms IH]; intro v; [reflexivity|].
  cbn [dstk]. rewrite retS_app, IH. cbn [retS gtr]. replace (3 + m - 2) with (S m) by lia. reflexivity.
Qed.
Lemma gtr_train Ms : forall g v, mk6 *> gtr Ms ([S0]^^g *> v) = trainR (map S Ms ++ [g]) v.
Proof. induction Ms as [|m Ms IH]; intros g v; [reflexivity|]. cbn [gtr map app trainR]. rewrite IH. reflexivity. Qed.
Lemma ret_run K W X : Forall (le 2) K -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr 0inf (K ++ KA) W X -[tm]->+ Barr0 (retS K (rs (tl0 W) X)).
Proof. intros HK HW. rewrite <- retS_fw by assumption. exact (leftend_ret_frame K W X HK HW). Qed.
Lemma rs_tl0_rep n X : rs (tl0 (repeat Tp (S n))) X = [S0]^^n *> X.
Proof. cbn [repeat tl0]. pose proof (rs_repP n [] X) as E. rewrite app_nil_r in E. exact E. Qed.
Section Walk.
Variable Q : nat.
Hypothesis HQ : 1 <= Q.
Definition mOK (e : Z) (H : nat) : Prop :=
  (e <= - Tthr Q)%Z /\ Z.even e = true /\ (0 <= Uout Q + e)%Z /\ (0 <= stepm Q e H + Uout Q)%Z.
Fixpoint wOK (e : Z) (Hs : list nat) : Prop :=
  match Hs with [] => True | H :: Hs' => mOK e H /\ wOK (stepm Q e H) Hs' end.
Fixpoint wEnd (e : Z) (Hs : list nat) : Z := match Hs with [] => e | H :: Hs' => wEnd (stepm Q e H) Hs' end.
Fixpoint wMs (e : Z) (Hs : list nat) : list nat :=
  match Hs with [] => [] | H :: Hs' => lin3s2_train.mmem Q e :: wMs (stepm Q e H) Hs' end.
Lemma walk_run Hs : forall e l0 r, wOK e Hs ->
  cfgR l0 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + e)) *> trainR Hs r) -[tm]->*
  cfgR (ls l0 (dstk (wMs e Hs))) 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + wEnd e Hs)) *> r).
Proof.
  induction Hs as [|H Hs IH]; intros e l0 r HO; [apply evstep_refl|].
  destruct HO as ((H1 & H2 & H3 & H4) & HO').
  cbn [trainR wMs wEnd]. eapply evstep_trans.
  - apply progress_evstep. exact (lin3s2_train.comp1 Q l0 e H (trainR Hs r) HQ H1 H2 H3 H4).
  - cbn [dstk]. rewrite ls_app'. apply IH. exact HO'.
Qed.
Variables (e : nat -> Z) (H : nat -> nat).
Hypothesis He : forall i, e (S i) = stepm Q (e i) (H i).
Lemma wEnd_seq n : forall k T, wEnd (e k) (map H (seq k n) ++ T) = wEnd (e (k + n)) T.
Proof.
  induction n as [|n IH]; intros k T; [rewrite Nat.add_0_r; reflexivity|].
  cbn [seq map app wEnd]. rewrite <- He, IH. replace (k + S n) with (S k + n) by lia. reflexivity.
Qed.
Lemma wMs_seq n : forall k T,
  wMs (e k) (map H (seq k n) ++ T) = map (fun i => lin3s2_train.mmem Q (e i)) (seq k n) ++ wMs (e (k + n)) T.
Proof.
  induction n as [|n IH]; intros k T; [rewrite Nat.add_0_r; reflexivity|].
  cbn [seq map app wMs]. rewrite <- He, IH. replace (k + S n) with (S k + n) by lia. reflexivity.
Qed.
Lemma wOK_seq n : forall k T, (forall i, k <= i < k + n -> mOK (e i) (H i)) -> wOK (e (k + n)) T ->
  wOK (e k) (map H (seq k n) ++ T).
Proof.
  induction n as [|n IH]; intros k T HA HT; [rewrite Nat.add_0_r in HT; exact HT|].
  cbn [seq map app wOK]. split; [apply HA; lia|]. rewrite <- He. apply IH.
  - intros i Hi. apply HA. lia.
  - replace (S k + n) with (k + S n) by lia. exact HT.
Qed.
End Walk.
Lemma death_tail q Y : trainR (map S (Mdeath q 2)) (mk6 *> [S0]^^6 *> Y) = trainR (lin3d32_climb.hc q) Y.
Proof.
  induction q as [|q IH]; [reflexivity|].
  rewrite lin3d31_child.Mdeath_cons. change (lin3d32_climb.hc (S q)) with (6 * Lp (S q) :: lin3d32_climb.hc q).
  cbn [map trainR]. rewrite IH. f_equal. f_equal. f_equal. cbn [Lp]. lia.
Qed.
Section WalkSeq.
Variable Q : nat.
Hypothesis HQ : 1 <= Q.
Variables (e : nat -> Z) (H : nat -> nat).
Hypothesis He : forall i, e (S i) = stepm Q (e i) (H i).
Lemma walk_seq k h l0 r : (forall i, i < k -> mOK Q (e i) (H i)) -> mOK Q (e k) h ->
  cfgR l0 2 (enc (phiO Q (2 * Lp Q - 2))) (tc t1 *> [S0]^^(Z.to_nat (Uout Q + e 0)) *> trainR (map H (seq 0 k) ++ [h]) r) -[tm]->*
  cfgR (ls l0 (dstk (map (fun i => lin3s2_train.mmem Q (e i)) (seq 0 (S k))))) 2 (enc (phiO Q (2 * Lp Q - 2)))
       (tc t1 *> [S0]^^(Z.to_nat (Uout Q + stepm Q (e k) h)) *> r).
Proof.
  intros HA Hh.
  pose proof (walk_run Q HQ (map H (seq 0 k) ++ [h]) (e 0) l0 r) as W.
  rewrite (wEnd_seq Q HQ e H He k 0 [h]), (wMs_seq Q HQ e H He k 0 [h]) in W. cbn [Nat.add wEnd wMs] in W.
  rewrite seq_S, map_app. cbn [Nat.add map]. apply W.
  apply (wOK_seq Q HQ e H He k 0 [h]).
  - intros i Hi. apply HA. lia.
  - cbn [Nat.add wOK]. split; [exact Hh | exact I].
Qed.
End WalkSeq.
Lemma ret_debris Kc m0 Ms n X : Forall (le 2) Kc ->
  lin3w_wipe.CHr 0inf (dstk (m0 :: Ms) ++ Kc ++ KA) (repeat Tp (S n)) X -[tm]->+
  Barr0 (retS Kc ([S0]^^(S m0) *> trainR (map S Ms ++ [n]) X)).
Proof.
  intro HK. rewrite app_assoc.
  pose proof (ret_run (dstk (m0 :: Ms) ++ Kc) (repeat Tp (S n)) X) as R.
  rewrite retS_app, retS_dstk, rs_tl0_rep in R. cbn [gtr] in R. rewrite gtr_train in R.
  apply R; [apply Forall_app; split; [apply dstk_ge2 | exact HK] | reflexivity].
Qed.
Lemma Mdeath_p p : 1 <= p -> Mdeath p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2.
Proof.
  destruct p as [|q]; [lia|]. intros _. rewrite lin3d31_child.Mdeath_cons. replace (S q - 1) with q by lia.
  f_equal. cbn [Lp]. lia.
Qed.
Lemma Lp_pos1 p : 1 <= Lp p.
Proof. destruct p; cbn [Lp]; lia. Qed.
Lemma trainR_snoc0 T : forall g Z0, 1 <= g -> trainR (T ++ [g - 1]) ([S0] *> Z0) = trainR (T ++ [g]) Z0.
Proof.
  induction T as [|h T IH]; intros g Z0 Hg; cbn [app trainR].
  - destruct g as [|g]; [lia|]. replace (S g - 1) with g by lia.
    change ([S0] *> Z0) with (S0 >> Z0). rewrite lin3w_episodes.zeros_snoc'. reflexivity.
  - rewrite IH by exact Hg. reflexivity.
Qed.
Section Body.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc:list nat) (gA0 gB0 NA NB:nat).
Definition eA0 : Z := (Z.of_nat gA0 - Uout (S p))%Z.
Definition eB0 : Z := (Z.of_nat gB0 - Uout p)%Z.
Fixpoint eAB (i : nat) : Z * Z :=
  match i with
  | O => (eA0, eB0)
  | S i' => let a' := stepm (S p) (fst (eAB i')) (S (lin3s2_train.mmem p (snd (eAB i')))) in
            (a', stepm p (snd (eAB i')) (S (lin3s2_train.mmem (S p) a')))
  end.
Definition eA (i : nat) : Z := fst (eAB i).
Definition eB (i : nat) : Z := snd (eAB i).
Definition mA (i : nat) : nat := lin3s2_train.mmem (S p) (eA i).
Definition mB (i : nat) : nat := lin3s2_train.mmem p (eB i).
Definition HA (i : nat) : nat := S (mB i).
Definition HB (i : nat) : nat := S (mA (S i)).
Lemma eA_S i : eA (S i) = stepm (S p) (eA i) (HA i).
Proof. reflexivity. Qed.
Lemma eB_S i : eB (S i) = stepm p (eB i) (HB i).
Proof. reflexivity. Qed.
Definition gd : nat := 6 * Lp p.
Definition SA (k : nat) (Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^gA0 *> trainR (map HA (seq 0 k) ++ [gd])
       (trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(N.to_nat Fb) *> R))).
Definition eAend (k : nat) : Z := stepm (S p) (eA k) gd.
Definition GN (k : nat) : N := Z.to_N (Uout (S p) + eAend k).
Definition n3 (k : nat) (x : N) : nat := Z.to_nat (aOf p x (GN k) - 2).
Definition eBend (k : nat) (x : N) : Z := stepm p (eB k) (n3 k x).
Definition FbN (k : nat) (x : N) : N := Z.to_N (eBend k x - Kd p).
Record CycOK (k : nat) (x Fb : N) : Prop := {
  cA_aff : forall i, i < k -> mOK (S p) (eA i) (HA i);
  cA_sp : mOK (S p) (eA k) gd;
  cFresh : FreshRun p x (GN k) Fb;
  cB_aff : forall i, i < k -> mOK p (eB i) (HB i);
  cB_sp : mOK p (eB k) (n3 k x);
  cKd : (Kd p <= eBend k x)%Z;
  cNB : NB <= hd O (map HB (seq 0 k) ++ [n3 k x]);
  cNA : NA <= HA 0 }.
Lemma gA0_eq : gA0 = Z.to_nat (Uout (S p) + eA 0).
Proof. change (eA 0) with eA0. unfold eA0. lia. Qed.
Lemma gB0_eq : gB0 = Z.to_nat (Uout p + eB 0).
Proof. change (eB 0) with eB0. unfold eB0. lia. Qed.
Lemma seq_map_shift (f : nat -> nat) k : map f (seq 1 k) = map (fun i => f (S i)) (seq 0 k).
Proof. rewrite <- seq_shift, map_map. reflexivity. Qed.
Variable xq : nat -> N.
Definition FbS (k0 : nat) (Fb0 : N) (d : nat) : N :=
  match d with O => Fb0 | S d' => FbN (k0 + d') (xq (k0 + d')) end.
Fixpoint RS (k0 : nat) (Fb0 : N) (R0 : side) (d : nat) : side :=
  match d with
  | O => R0
  | S d' => WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p (xq (k0 + d')) (FbS k0 Fb0 d'))) *> RS k0 Fb0 R0 d'
  end.
End Body.
End lin3e23_body.

Module lin3e23_seq.
Import lin3d16_comp lin3d25_comp lin3d25_train lin3d27_death lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body.
Local Open Scope Z_scope.
Notation p4 k := (4 ^ N.of_nat k)%N.
Record cst := { cUA : Z; cUB : Z; cCA : Z; cCB : Z; cTA : Z; cTB : Z; cKd : Z }.
Definition cstOK (p : nat) (c : cst) : bool :=
  (lin3s9_uo.UoQ (S p) =? cUA c) && (lin3s9_uo.UoQ p =? cUB c) &&
  (lin3s13_konst.cAN13 (S p) =? cCA c) && (lin3s13_konst.cAN13 p =? cCB c) &&
  (lin3s13_konst.TN13 (S p) =? cTA c) && (lin3s13_konst.TN13 p =? cTB c) && (lin3s13_konst.KdF13 p =? cKd c).
Lemma cstOK_ok p c : (1 <= p)%nat -> cstOK p c = true ->
  Uout (S p) = cUA c /\ Uout p = cUB c /\ cA (S p) = cCA c /\ cA p = cCB c /\
  Tthr (S p) = cTA c /\ Tthr p = cTB c /\ Kd p = cKd c.
Proof.
  intros Hp H. unfold cstOK in H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
  rewrite <- !lin3d25_window.UoN_eq, <- !lin3s9_uo.UoQ_eq.
  rewrite !lin3d39_inst.cAN_eq by lia. rewrite <- !lin3s13_konst.cAN13_eq.
  rewrite <- !lin3d25_window.TN_eq, <- !lin3s13_konst.TN13_eq.
  rewrite <- lin3m2_rcfg.KdF_eq, <- lin3s13_konst.KdF13_eq.
  repeat split; assumption.
Qed.
Lemma mmem_S Q e : 1 <= 2 ^ muZ Q - cA Q - 3 * e ->
  Z.of_nat (S (lin3s2_train.mmem Q e)) = 2 ^ muZ Q - cA Q - 3 * e.
Proof. unfold lin3s2_train.mmem. intro H. lia. Qed.
Definition mok (U T e e' : Z) : bool := (e <=? - T) && Z.even e && (0 <=? U + e) && (0 <=? e' + U).
Lemma mok_ok U T e e' : mok U T e e' = true -> e <= - T /\ Z.even e = true /\ 0 <= U + e /\ 0 <= e' + U.
Proof.
  unfold mok. intro H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end. auto.
Qed.
Section Seq.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z).
Definition WA : Z := 2 ^ Z.of_nat (2 * S p + 3).
Definition WB : Z := 2 ^ Z.of_nat (2 * p + 3).
Definition stA (a b : Z) : Z := 4 * a + ((WB - cCB c - 3 * b) - WA) + cCA c.
Definition stB (b a' : Z) : Z := 4 * b + ((WA - cCA c - 3 * a') - WB) + cCB c.
Fixpoint zAB (i : nat) : Z * Z :=
  match i with
  | O => (gA0 - cUA c, gB0 - cUB c)
  | S i' => let '(a, b) := zAB i' in let a' := stA a b in (a', stB b a')
  end.
Definition zA (i : nat) : Z := fst (zAB i).
Definition zB (i : nat) : Z := snd (zAB i).
Lemma zA_S i : zA (S i) = stA (zA i) (zB i).
Proof. unfold zA, zB. cbn [zAB]. destruct (zAB i) as [a b]. reflexivity. Qed.
Lemma zB_S i : zB (S i) = stB (zB i) (zA (S i)).
Proof. unfold zA, zB. cbn [zAB]. destruct (zAB i) as [a b]. reflexivity. Qed.
Definition IZ : Z := 4 * (gA0 - cUA c) + (gB0 - cUB c).
Theorem cb_inv i : 4 * zA i + zB i = IZ.
Proof.
  induction i as [|i IH]; [reflexivity|]. rewrite zB_S, zA_S. unfold stB, stA. unfold IZ in *. lia.
Qed.
Definition gdZ : Z := 2 * 4 ^ Z.of_nat (S p) - 2.
Definition eAeZ (i : nat) : Z := 4 * zA i + (gdZ - WA) + cCA c.
Definition GZ (i : nat) : Z := cUA c + eAeZ i.
Definition ccZ : Z := EvF K + 2 - 2 * 4 ^ Z.of_nat (S p) - cUA c - gdZ + WA - cCA c.
Definition xZ (i : nat) : Z := EvF K - (GZ i - 2) - 2 * 4 ^ Z.of_nat (S p).
Lemma xZ_eq i : xZ i = ccZ - 4 * zA i.
Proof. unfold xZ, GZ, eAeZ, ccZ. lia. Qed.
Definition xqN (i : nat) : N := xs (x0Kap kap) (DKap kap) (S i).
Definition n3Z (i : nat) : Z := aK p K (xqN i) (Z.to_N (GZ i)) - 2.
Definition eBeZ (i : nat) : Z := 4 * zB i + (n3Z i - WB) + cCB c.
Definition FbZ (i : nat) : Z := eBeZ i - cKd c.
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Definition affOK (i : nat) : bool :=
  mok (cUA c) (cTA c) (zA i) (zA (S i)) && mok (cUB c) (cTB c) (zB i) (zB (S i)) &&
  (1 <=? WB - cCB c - 3 * zB i) && (1 <=? WA - cCA c - 3 * zA (S i)) && (1 <=? WA - cCA c - 3 * zA i).
Lemma affOK_ok i : affOK i = true ->
  (zA i <= - cTA c /\ Z.even (zA i) = true /\ 0 <= cUA c + zA i /\ 0 <= zA (S i) + cUA c) /\
  (zB i <= - cTB c /\ Z.even (zB i) = true /\ 0 <= cUB c + zB i /\ 0 <= zB (S i) + cUB c) /\
  1 <= WB - cCB c - 3 * zB i /\ 1 <= WA - cCA c - 3 * zA (S i) /\ 1 <= WA - cCA c - 3 * zA i.
Proof.
  unfold affOK. intro H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  repeat split; try assumption; try (apply mok_ok in H; tauto);
    match goal with H0 : mok (cUB c) _ _ _ = true |- _ => apply mok_ok in H0; tauto end.
Qed.
Lemma z_eq m : (forall i, (i < m)%nat -> affOK i = true) ->
  forall i, (i <= m)%nat -> eA p gAn gBn i = zA i /\ eB p gAn gBn i = zB i.
Proof.
  intros HAf. destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  induction i as [|i IH]; intro Hi.
  - unfold eA, eB, zA, zB. cbn [eAB zAB fst snd]. unfold eA0, eB0. rewrite EUA, EUB. lia.
  - destruct (IH ltac:(lia)) as [Ea Eb].
    destruct (affOK_ok i (HAf i ltac:(lia))) as (_ & _ & H3 & H4 & _).
    assert (EA' : eA p gAn gBn (S i) = zA (S i)).
    { rewrite eA_S. unfold HA, mB. rewrite stepm_eq, mmem_S; rewrite ?Ea, ?Eb, ?ECA, ?ECB; unfold muZ.
      - rewrite zA_S. unfold stA, WA, WB. reflexivity.
      - exact H3. }
    split; [exact EA'|].
    rewrite eB_S. unfold HB, mA. rewrite stepm_eq, mmem_S; rewrite ?EA', ?Eb, ?ECA, ?ECB; unfold muZ.
    + rewrite zB_S. unfold stB, WA, WB. reflexivity.
    + exact H4.
Qed.
Definition spC (i : nat) (a b : Z) (x Fb : N) : bool :=
  let eAe := 4 * a + (gdZ - WA) + cCA c in
  let G := cUA c + eAe in
  let n3 := aK p K x (Z.to_N G) - 2 in
  let eBe := 4 * b + (n3 - WB) + cCB c in
  mok (cUA c) (cTA c) a eAe && (6 <=? G) && (EvF K - (G - 2) =? Z.of_N (x + 2 * p4 (S p))) &&
  (4100 <=? Fb)%N && (0 <=? gK p K x Fb) && (0 <=? n3) &&
  mok (cUB c) (cTB c) b eBe && (cKd c <=? eBe) &&
  (NB <=? (if Nat.eqb i 0 then n3 else WA - cCA c - 3 * zA 1)) &&
  (NA <=? WB - cCB c - 3 * zB 0) && (1 <=? WB - cCB c - 3 * zB 0).
Definition spOK (i : nat) (Fb : N) : bool := spC i (zA i) (zB i) (xqN i) Fb.
Theorem cyc_ok k0w jw j0 k Fb : winsB p k0w jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  (2 * S k + kap + 2 <= S p)%nat -> (forall i, (i < k)%nat -> affOK i = true) -> spOK k Fb = true ->
  CycOK p gAn gBn (Z.to_nat NA) (Z.to_nat NB) k (xqN k) Fb /\
  FbN p gAn gBn k (xqN k) = Z.to_N (FbZ k).
Proof.
  intros HW Hk HP Hj HAff HS.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  destruct (kOK_ok p K HK) as (EE & Ea & Eg).
  pose proof (z_eq k HAff) as HZ. destruct (HZ k (le_n k)) as [EAk EBk].
  unfold spOK, spC in HS. cbv zeta in HS.
  fold (eAeZ k) in HS. fold (GZ k) in HS. fold (n3Z k) in HS. fold (eBeZ k) in HS.
  repeat (apply andb_prop in HS as [HS ?]).
  repeat match goal with
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : mok _ _ _ _ = true |- _ => apply mok_ok in H
  end.
  assert (F1 : eAend p gAn gBn k = eAeZ k).
  { unfold eAend. rewrite stepm_eq, EAk, ECA. unfold gd. rewrite lin3d32_climb.six_Lp. unfold muZ, eAeZ, gdZ, WA. reflexivity. }
  assert (F2 : GN p gAn gBn k = Z.to_N (GZ k)).
  { unfold GN. rewrite F1, EUA. reflexivity. }
  assert (F3 : n3 p gAn gBn k (xqN k) = Z.to_nat (n3Z k)).
  { unfold n3. rewrite Ea, F2. reflexivity. }
  assert (F4 : eBend p gAn gBn k (xqN k) = eBeZ k).
  { unfold eBend. rewrite stepm_eq, EBk, F3, ECB. rewrite Z2Nat.id by assumption. unfold muZ, eBeZ, WB. reflexivity. }
  split.
  2: { unfold FbN. rewrite F4, EKd. reflexivity. }
  constructor.
  - intros i Hi. destruct (HZ i ltac:(lia)) as [E1 _]. destruct (HZ (S i) ltac:(lia)) as [E2 _].
    destruct (affOK_ok i (HAff i Hi)) as ((A1 & A2 & A3 & A4) & _).
    unfold mOK. rewrite <- eA_S, E1, E2, ETA, EUA. auto.
  - unfold mOK. fold (eAend p gAn gBn k). rewrite F1, EAk, ETA, EUA. repeat split; assumption.
  - rewrite F2.
    apply (counter_all p k0w jw kap j0 HW Hk HP (S k) Hj (Z.to_N (GZ k)) Fb).
    + lia.
    + assumption.
    + rewrite EE. fold (xqN k).
      match goal with H : EvF K - (GZ k - 2) = _ |- _ => rewrite <- H end. lia.
    + fold (xqN k). rewrite Eg. assumption.
  - intros i Hi. destruct (HZ i ltac:(lia)) as [_ E1]. destruct (HZ (S i) ltac:(lia)) as [_ E2].
    destruct (affOK_ok i (HAff i Hi)) as (_ & (A1 & A2 & A3 & A4) & _).
    unfold mOK. rewrite <- eB_S, E1, E2, ETB, EUB. auto.
  - unfold mOK. fold (eBend p gAn gBn k (xqN k)). rewrite F4, EBk, ETB, EUB.
    match goal with H : _ /\ _ /\ _ /\ 0 <= eBeZ k + _ |- _ => destruct H as (A1 & A2 & A3 & A4) end. auto.
  - rewrite F4, EKd. assumption.
  - destruct k as [|k'].
    + cbn [seq map app hd]. rewrite F3.
      match goal with H : NB <= (if Nat.eqb 0 0 then _ else _) |- _ => cbn [Nat.eqb] in H end. lia.
    + cbn [seq map app hd]. unfold HB, mA.
      destruct (HZ 1%nat ltac:(lia)) as [E1 _].
      destruct (affOK_ok O (HAff O ltac:(lia))) as (_ & _ & _ & A4 & _).
      pose proof (mmem_S (S p) (eA p gAn gBn 1)) as M. rewrite E1, ECA in M. unfold muZ in M. fold WA in M.
      specialize (M A4).
      rewrite E1.
      match goal with H : NB <= (if Nat.eqb (S k') 0 then _ else _) |- _ => cbn [Nat.eqb] in H end. lia.
  - unfold HA, mB. destruct (HZ O ltac:(lia)) as [_ E0].
    pose proof (mmem_S p (eB p gAn gBn 0)) as M. rewrite E0, ECB in M. unfold muZ in M. fold WB in M.
    rewrite E0.
    match goal with H : 1 <= WB - cCB c - 3 * zB 0 |- _ => specialize (M H) end. lia.
Qed.
Fixpoint affL (n : nat) (a b : Z) : bool :=
  match n with
  | O => true
  | S n' => let a' := stA a b in let b' := stB b a' in
            mok (cUA c) (cTA c) a a' && mok (cUB c) (cTB c) b b' &&
            (1 <=? WB - cCB c - 3 * b) && (1 <=? WA - cCA c - 3 * a') && (1 <=? WA - cCA c - 3 * a) && affL n' a' b'
  end.
Lemma affL_ok n : forall i0, affL n (zA i0) (zB i0) = true -> forall i, (i0 <= i < i0 + n)%nat -> affOK i = true.
Proof.
  induction n as [|n IH]; intros i0 H i Hi; [lia|].
  cbn [affL] in H. cbv zeta in H. rewrite <- zA_S, <- zB_S in H. apply andb_prop in H as [H1 H2].
  destruct (Nat.eq_dec i i0) as [->|Hne]; [exact H1|]. apply (IH (S i0) H2). lia.
Qed.
Definition FbQ (k0 : nat) (Fb0 : N) (d : nat) : N := match d with O => Fb0 | S d' => Z.to_N (FbZ (k0 + d')) end.
Fixpoint spL (n i : nat) (a b : Z) (x Fb : N) : bool :=
  match n with
  | O => true
  | S n' =>
    spC i a b x Fb &&
    spL n' (S i) (stA a b) (stB b (stA a b)) (16 * x - DKap kap)%N
        (Z.to_N (4 * b + ((aK p K x (Z.to_N (cUA c + (4 * a + (gdZ - WA) + cCA c))) - 2) - WB) + cCB c - cKd c))
  end.
Lemma spL_ok n : forall i Fb, spL n i (zA i) (zB i) (xqN i) Fb = true ->
  forall d, (d < n)%nat -> spOK (i + d) (FbQ i Fb d) = true.
Proof.
  induction n as [|n IH]; intros i Fb H d Hd; [lia|].
  cbn [spL] in H. apply andb_prop in H as [H1 H2].
  rewrite <- zA_S, <- zB_S in H2.
  change (16 * xqN i - DKap kap)%N with (xqN (S i)) in H2.
  change (Z.to_N (4 * zB i + ((aK p K (xqN i) (Z.to_N (cUA c + (4 * zA i + (gdZ - WA) + cCA c))) - 2) - WB) + cCB c - cKd c))
    with (Z.to_N (FbZ i)) in H2.
  destruct d as [|d]; [rewrite Nat.add_0_r; exact H1|].
  pose proof (IH (S i) _ H2 d ltac:(lia)) as G. replace (i + S d)%nat with (S i + d)%nat by lia.
  destruct d as [|d]; cbn [FbQ] in G |- *.
  - rewrite !Nat.add_0_r in *. exact G.
  - replace (i + S d)%nat with (S i + d)%nat by lia. exact G.
Qed.
Definition bodyB (k0 n : nat) (Fb0 : N) : bool :=
  affL (k0 + n - 1) (gA0 - cUA c) (gB0 - cUB c) && spL n k0 (zA k0) (zB k0) (xqN k0) Fb0.
End Seq.
End lin3e23_seq.

Module lin3e25_stop.
Import lin3d26_debris lin3b2_rle lin3b2_sim lin3m2_ahalf lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq.
Lemma dstk_snoc' Ms : forall m, dstk (Ms ++ [m]) = [2; 3 + m] ++ dstk Ms.
Proof.
  induction Ms as [|a Ms IH]; intro m; [reflexivity|].
  cbn [app dstk]. rewrite IH. cbn [app]. reflexivity.
Qed.
Lemma RS_S p a b xq k0 Fb0 R0 d :
  RS p a b xq k0 Fb0 R0 (S d) =
  WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p (xq (k0 + d)) (FbS p a b xq k0 Fb0 d))) *> RS p a b xq k0 Fb0 R0 d.
Proof. reflexivity. Qed.
Lemma WOvR_den Pb Y r : den (rle_cells (lin3s10_core.WOvC Pb) ++ Y) r = WOv Pb *> den Y r.
Proof. rewrite den_app, rle_cells_den, lin3s10_core.WOvC_eq, lin3m3_ovf.WOvN_eq. reflexivity. Qed.
Local Open Scope Z_scope.
Section StopF.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Lemma FbS_FbQ k0w jw j0 k0 n Fb0 : winsB p k0w jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  (2 * (k0 + n) + kap + 2 <= S p)%nat -> bodyB p c K kap gA0 gB0 NA NB k0 n Fb0 = true ->
  forall d, (d <= n)%nat -> FbS p gAn gBn (xqN kap) k0 Fb0 d = FbQ p c K kap gA0 gB0 k0 Fb0 d.
Proof using Hp HgA HgB HC HK.
  intros HW Hk HP Hj HB. unfold bodyB in HB. apply andb_prop in HB as [HB1 HB2].
  assert (HAff : forall i, (i < k0 + n - 1)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. apply (affL_ok p c gA0 gB0 Hp (k0 + n - 1) O HB1). lia. }
  pose proof (spL_ok p c K kap gA0 gB0 NA NB Hp n k0 Fb0 HB2) as HSp.
  intros [|d] Hd; [reflexivity|]. cbn [FbS FbQ]. unfold FbS.
  apply (cyc_ok p c K kap gA0 gB0 NA NB Hp HgA HgB HC HK k0w jw j0 (k0 + d) (FbQ p c K kap gA0 gB0 k0 Fb0 d) HW Hk HP);
    [lia | | apply HSp; lia].
  intros i Hi. apply HAff. lia.
Qed.
End StopF.
End lin3e25_stop.

Module lin3e23_end.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d28_dd lin3d24_leftend lin3e22_fam
 lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq.
Lemma trainR_app A : forall B r, trainR (A ++ B) r = trainR A (trainR B r).
Proof. induction A as [|h A IH]; intros B r; [reflexivity|]. cbn [app trainR]. rewrite IH. reflexivity. Qed.
Lemma hc_p p : 1 <= p -> lin3d32_climb.hc p = 6 * Lp p :: lin3d32_climb.hc (p - 1).
Proof. destruct p as [|q]; [lia|]. intros _. replace (S q - 1) with q by lia. reflexivity. Qed.
Theorem stop_state p KAc gA0 gB0 k Fb R : 1 <= p ->
  (forall i, i < k -> mOK (S p) (eA p gA0 gB0 i) (HA p gA0 gB0 i)) ->
  SA p KAc gA0 gB0 k Fb R -[tm]->*
  cfgR (ls 0inf (dstk (map (mA p gA0 gB0) (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (Uout (S p) + eA p gA0 gB0 k)) *>
     trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Proof.
  intros Hp HA1. unfold SA. rewrite trainR_app. change (trainR [gd p] ?x) with (mk6 *> [S0]^^(gd p) *> x).
  rewrite (hc_p p Hp). cbn [trainR]. fold (gd p).
  set (X := mk6 *> [S0]^^(gd p) *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
  pose proof (walk_run (S p) ltac:(lia) (map (HA p gA0 gB0) (seq 0 k) ++ []) (eA p gA0 gB0 0) (ls 0inf (KAc ++ KA)) X) as W.
  rewrite (wEnd_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []) in W.
  rewrite (wMs_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []) in W.
  cbn [Nat.add wEnd wMs] in W. rewrite !app_nil_r in W. rewrite <- gA0_eq, <- ls_app' in W.
  2: exact Hp.
  apply W. rewrite <- (app_nil_r (map _ _)).
  apply (wOK_seq (S p) ltac:(lia) (eA p gA0 gB0) (HA p gA0 gB0) (eA_S p gA0 gB0) k 0 []).
  - intros i Hi. apply HA1. lia.
  - exact I.
Qed.
Local Open Scope Z_scope.
Theorem stop_ok p c gA0 gB0 KAc k Fb R : (1 <= p)%nat -> 0 <= gA0 -> 0 <= gB0 -> cstOK p c = true ->
  affL p c k (gA0 - cUA c) (gB0 - cUB c) = true ->
  SA p KAc (Z.to_nat gA0) (Z.to_nat gB0) k Fb R -[tm]->*
  cfgR (ls 0inf (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 k)) ++ KAc ++ KA)) 2
    (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (cUA c + zA p c gA0 gB0 k)) *>
     trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Proof.
  intros Hp HgA HgB HC HL.
  assert (HAff : forall i, (i < k)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. apply (affL_ok p c gA0 gB0 Hp k O HL). lia. }
  pose proof (z_eq p c gA0 gB0 Hp HgA HgB HC k HAff) as HZ.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  destruct (HZ k (le_n k)) as [Ek _]. rewrite <- Ek, <- EUA.
  apply stop_state; [exact Hp|].
  intros i Hi. destruct (HZ i ltac:(lia)) as [E1 _]. destruct (HZ (S i) ltac:(lia)) as [E2 _].
  destruct (affOK_ok p c gA0 gB0 i (HAff i Hi)) as ((A1 & A2 & A3 & A4) & _).
  unfold mOK. rewrite <- eA_S, E1, E2, ETA, EUA. auto.
Qed.
Local Close Scope Z_scope.
Definition Start (p : nat) (KAc : list nat) (G Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Local Open Scope Z_scope.
Section StartZ.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB0 : Z).
Definition x0N : N := xs (x0Kap kap) (DKap kap) 0.
Definition G0Z : Z := EvF K + 2 - Z.of_N (x0N + 2 * 4 ^ N.of_nat (S p)).
Definition n0Z : Z := aK p K x0N (Z.to_N G0Z) - 2.
Definition dBZ : Z := (WA p - cCA c - 3 * zA p c gA0 gB0 0) - gB0.
Definition y0Z : Z := n0Z - dBZ - cUB c.
Definition Fb1Z : Z := y0Z - cKd c.
Definition c0B (Fb0 : N) : bool :=
  (6 <=? G0Z) && (4100 <=? Fb0)%N && (0 <=? gK p K x0N Fb0) && (NB0 <=? n0Z) && (0 <=? dBZ) && (dBZ <=? n0Z) &&
  (cKd c <=? y0Z) && (NA <=? gdZ p) && (1 <=? WA p - cCA c - 3 * zA p c gA0 gB0 0).
End StartZ.
End lin3e23_end.

Module lin3e25_body.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend
 lin3d38_level0 lin3b2_rle lin3m2_ahalf lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq lin3e23_end.
Definition Fin (v : side) : Prop := exists X : list run, v = den X 0inf.
Lemma Fin_den X : Fin (den X 0inf).
Proof. exists X. reflexivity. Qed.
Lemma Fin_app (l : list Sym) v : Fin v -> Fin (l *> v).
Proof.
  intros [X ->]. induction l as [|a l [Y IH]]; [exists X; reflexivity|].
  exists ((a, 1%N) :: Y). cbn [den]. rewrite <- IH. reflexivity.
Qed.
Lemma Fin_pow n v : Fin v -> Fin ([S0]^^n *> v).
Proof. intros [X ->]. exists ((S0, N.of_nat n) :: X). cbn [den]. rewrite Nat2N.id. reflexivity. Qed.
Lemma Fin_trainR T : forall v, Fin v -> Fin (trainR T v).
Proof.
  induction T as [|h T IH]; intros v Hv; [exact Hv|].
  cbn [trainR]. apply Fin_app, Fin_pow, IH, Hv.
Qed.
Section BodyF.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eA := (eA p gA0 gB0).
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation SA := (SA p KAc gA0 gB0).
Local Notation gd := (gd p).
Local Notation eAend := (eAend p gA0 gB0).
Local Notation GN := (GN p gA0 gB0).
Local Notation n3 := (n3 p gA0 gB0).
Local Notation eBend := (eBend p gA0 gB0).
Local Notation FbN := (FbN p gA0 gB0).
Local Notation CycOK := (CycOK p gA0 gB0 NA NB).
Definition MemoBf : Prop := forall n v, Fin v -> NB <= n ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> mk6 *> [S0]^^n *> v)) -[tm]->*
  cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p))) (tc t1 *> [S0]^^gB0 *> mk6 *> [S0]^^n *> v).
Definition MemoAf : Prop := forall n v, Fin v -> NA <= n ->
  Barr0 (retS KBc ([S0]^^n *> v)) -[tm]->*
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p)))) (tc t1 *> [S0]^^gA0 *> mk6 *> [S0]^^n *> v).
Theorem cycle_runF k x Fb R : Fin R -> MemoAf -> MemoBf -> CycOK k x Fb ->
  SA k Fb R -[tm]->+ SA (S k) (FbN k x) (WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
Proof.
  intros HR MA MB [HAa HAs HF HBa HBs HKd HNB HNA].
  set (Dth := fun (f : nat) (r : side) => trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^f *> r)).
  set (X := WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
  assert (HX : Fin X) by (apply Fin_app, Fin_pow, HR).
  pose proof (walk_seq (S p) ltac:(lia) eA HA (eA_S p gA0 gB0) k gd (ls 0inf (KAc ++ KA)) (Dth (N.to_nat Fb) R) HAa HAs) as W1.
  rewrite <- (gA0_eq p Hp gA0 gB0) in W1. fold (eAend k) in W1.
  change (map (fun i => lin3s2_train.mmem (S p) (eA i)) (seq 0 (S k))) with (map mA (seq 0 (S k))) in W1.
  rewrite <- ls_app' in W1.
  destruct (HF 0inf (dstk (map mA (seq 0 (S k))) ++ KAc ++ KA) R) as (rho & nE & Ea & W2).
  replace (N.to_nat (GN k)) with (Z.to_nat (Uout (S p) + eAend k)) in W2 by (unfold lin3e23_body.GN; lia).
  assert (En : 3 + (3 * rho + nE) = n3 k x) by (unfold lin3e23_body.n3; lia).
  rewrite En in W2. fold X in W2.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 k)) (n3 k x) X HKA) as W3.
  change (mA 0 :: map mA (seq 1 k)) with (map mA (seq 0 (S k))) in W3.
  rewrite (seq_map_shift mA k), map_map in W3. change (fun i => S (mA (S i))) with HB in W3.
  pose proof (walk_seq p Hp eB HB (eB_S p gA0 gB0) k (n3 k x) (ls 0inf (KBc ++ KA)) X HBa HBs) as W5.
  rewrite <- (gB0_eq p Hp gA0 gB0) in W5. fold (eBend k x) in W5.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 (S k))) with (map mB (seq 0 (S k))) in W5.
  rewrite <- ls_app' in W5.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [n3 k x]) X)) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 k) ++ [n3 k x]) X)).
  { destruct (map HB (seq 0 k) ++ [n3 k x]) as [|h T] eqn:EL.
    - destruct (map HB (seq 0 k)); discriminate.
    - cbn [hd] in HNB. cbn [trainR]. exact (MB h (trainR T X) (Fin_trainR T X HX) HNB). }
  destruct HBs as (_ & _ & _ & HBpos).
  pose proof (lin3m1_shed.train_free_x p (eBend k x) (Z.to_nat (Uout p + eBend k x)) 0inf []
                (dstk (map mB (seq 0 (S k))) ++ KBc ++ KA) 2 X Hp (Forall_nil _)
                ltac:(unfold lin3e23_body.eBend; lia) HKd) as W6.
  cbn [app] in W6.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W6. cbn [hd tl lin3w_episodes.fw fold_left] in W6.
  rewrite (rs_tl0_rep 6) in W6.
  change lin3d27_death.Ddeath with Dd in W6.
  rewrite death_tail in W6.
  change (6 * Lp p) with gd in W6.
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 k)) (gd - 1)
                ([S0] *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eBend k x - Kd p)) *> X)) HKB) as W7.
  change (mB 0 :: map mB (seq 1 k)) with (map mB (seq 0 (S k))) in W7.
  eapply evstep_progress_trans; [exact W1|].
  eapply progress_trans; [exact W2|].
  eapply progress_evstep_trans; [exact W3|].
  eapply evstep_trans; [exact W4|].
  eapply evstep_trans; [exact W5|].
  apply progress_evstep.
  eapply progress_trans; [exact W6|].
  eapply progress_evstep_trans; [exact W7|].
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  rewrite trainR_snoc0 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 k)) ++ [gd])
                 (trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eBend k x - Kd p)) *> X)))).
  { apply Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  unfold lin3e23_body.SA.
  replace (N.to_nat (FbN k x)) with (Z.to_nat (eBend k x - Kd p)) by (unfold lin3e23_body.FbN; lia).
  change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app trainR].
  rewrite (map_map mB S) in W8 |- *. change (fun i => S (mB i)) with HA in W8 |- *.
  exact W8.
Qed.
Variable xq : nat -> N.
Lemma Fin_RS k0 Fb0 R0 n : Fin R0 -> Fin (RS p gA0 gB0 xq k0 Fb0 R0 n).
Proof. intro H. induction n as [|n IH]; [exact H|]. cbn [RS]. apply Fin_app, Fin_pow, IH. Qed.
Theorem counter_runF k0 Fb0 R0 n : Fin R0 -> MemoAf -> MemoBf ->
  (forall d, d < n -> CycOK (k0 + d) (xq (k0 + d)) (FbS p gA0 gB0 xq k0 Fb0 d)) ->
  SA k0 Fb0 R0 -[tm]->* SA (k0 + n) (FbS p gA0 gB0 xq k0 Fb0 n) (RS p gA0 gB0 xq k0 Fb0 R0 n).
Proof.
  intros HR MA MB. induction n as [|n IH]; intro HC.
  - rewrite Nat.add_0_r. apply evstep_refl.
  - eapply evstep_trans; [apply IH; intros d Hd; apply HC; lia|].
    rewrite Nat.add_succ_r. apply progress_evstep.
    exact (cycle_runF (k0 + n) (xq (k0 + n)) (FbS p gA0 gB0 xq k0 Fb0 n) (RS p gA0 gB0 xq k0 Fb0 R0 n)
             (Fin_RS k0 Fb0 R0 n HR) MA MB (HC n ltac:(lia))).
Qed.
Definition MemoB0f (NB0 : nat) : Prop := forall n v, Fin v -> NB0 <= n ->
  Barr0 (retS KAc ([S0]^^n *> v)) -[tm]->*
  cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p)))
       (tc t1 *> [S0]^^(n - (S (mA 0) - gB0)) *> v).
Theorem cycle0_runF NB0 x G Fb R : Fin R ->
  MemoAf -> MemoB0f NB0 -> FreshRun p x G Fb ->
  NB0 <= Z.to_nat (aOf p x G - 2) -> NA <= gd ->
  (Kd p <= Z.of_nat (Z.to_nat (aOf p x G - 2) - (S (mA 0) - gB0)) - Uout p)%Z ->
  Start p KAc G Fb R -[tm]->+
  SA 0 (Z.to_N (Z.of_nat (Z.to_nat (aOf p x G - 2) - (S (mA 0) - gB0)) - Uout p - Kd p))
     (WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
Proof.
  intros HR MA MB HF HNB HNA HKd.
  set (n0 := Z.to_nat (aOf p x G - 2)) in *.
  set (dB := S (mA 0) - gB0) in *.
  set (y := (Z.of_nat (n0 - dB) - Uout p)%Z) in *.
  set (X := WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p x Fb)) *> R).
  assert (HX : Fin X) by (apply Fin_app, Fin_pow, HR).
  destruct (HF 0inf (KAc ++ KA) R) as (rho & nE & Ea & W1).
  assert (En : 3 + (3 * rho + nE) = n0) by (unfold n0; lia).
  rewrite En in W1. fold X in W1.
  pose proof (ret_run KAc (repeat Tp (S n0)) X HKA eq_refl) as W2. rewrite rs_tl0_rep in W2.
  pose proof (MB n0 X HX HNB) as W3. fold dB in W3.
  pose proof (lin3m1_shed.train_free_x p y (n0 - dB) 0inf [] (KBc ++ KA) 2 X Hp (Forall_nil _)
                ltac:(unfold y; lia) HKd) as W4.
  cbn [app] in W4.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W4. cbn [hd tl lin3w_episodes.fw fold_left] in W4.
  rewrite (rs_tl0_rep 6) in W4. change lin3d27_death.Ddeath with Dd in W4. rewrite death_tail in W4.
  change (6 * Lp p) with gd in W4.
  set (Y := trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (y - Kd p)) *> X)) in *.
  assert (HY : Fin Y) by (apply Fin_trainR, Fin_app, Fin_pow, HX).
  pose proof (ret_run KBc (repeat Tp (S (gd - 1))) ([S0] *> Y) HKB eq_refl) as W5. rewrite rs_tl0_rep in W5.
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  assert (E0 : [S0]^^(gd - 1) *> [S0] *> Y = [S0]^^gd *> Y).
  { replace gd with (S (gd - 1)) at 2 by lia.
    change ([S0] *> Y) with (S0 >> Y). rewrite lin3w_episodes.zeros_snoc'. reflexivity. }
  rewrite E0 in W5.
  pose proof (MA gd Y HY HNA) as W6.
  eapply progress_trans; [exact W1|].
  eapply progress_evstep_trans; [exact W2|].
  eapply evstep_trans; [exact W3|].
  apply progress_evstep.
  eapply progress_trans; [exact W4|].
  eapply progress_evstep_trans; [exact W5|].
  unfold lin3e23_body.SA. cbn [seq map app trainR].
  replace (N.to_nat (Z.to_N (y - Kd p))) with (Z.to_nat (y - Kd p)) by lia.
  exact W6.
Qed.
End BodyF.
Local Open Scope Z_scope.
Section SeqF.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Theorem counter_okF KAc KBc k0w jw j0 k0 n Fb0 R0 : Fin R0 -> Forall (le 2) KAc -> Forall (le 2) KBc ->
  MemoAf p KAc KBc gAn (Z.to_nat NA) -> MemoBf p KAc KBc gAn gBn (Z.to_nat NB) ->
  winsB p k0w jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  (2 * (k0 + n) + kap + 2 <= S p)%nat -> bodyB p c K kap gA0 gB0 NA NB k0 n Fb0 = true ->
  SA p KAc gAn gBn k0 Fb0 R0 -[tm]->*
  SA p KAc gAn gBn (k0 + n) (FbQ p c K kap gA0 gB0 k0 Fb0 n) (RS p gAn gBn (xqN kap) k0 Fb0 R0 n).
Proof.
  intros HR HKA HKB MA MB HW Hk HP Hj HB. unfold bodyB in HB. apply andb_prop in HB as [HB1 HB2].
  assert (HAff : forall i, (i < k0 + n - 1)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. apply (affL_ok p c gA0 gB0 Hp (k0 + n - 1) O HB1). lia. }
  pose proof (spL_ok p c K kap gA0 gB0 NA NB Hp n k0 Fb0 HB2) as HSp.
  assert (HCy : forall d, (d < n)%nat ->
            CycOK p gAn gBn (Z.to_nat NA) (Z.to_nat NB) (k0 + d) (xqN kap (k0 + d)) (FbQ p c K kap gA0 gB0 k0 Fb0 d) /\
            FbN p gAn gBn (k0 + d) (xqN kap (k0 + d)) = Z.to_N (FbZ p c K kap gA0 gB0 (k0 + d))).
  { intros d Hd.
    apply (cyc_ok p c K kap gA0 gB0 NA NB Hp HgA HgB HC HK k0w jw j0 (k0 + d) (FbQ p c K kap gA0 gB0 k0 Fb0 d) HW Hk HP);
      [(clear - Hd Hj;lia) | | apply HSp; exact Hd].
    intros i Hi. apply HAff. lia. }
  assert (HFb : forall d, (d <= n)%nat -> FbS p gAn gBn (xqN kap) k0 Fb0 d = FbQ p c K kap gA0 gB0 k0 Fb0 d).
  { intros [|d] Hd; [reflexivity|]. cbn [FbS FbQ]. unfold FbS. apply (HCy d). lia. }
  rewrite <- (HFb n (le_n n)).
  apply (counter_runF p Hp KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB (xqN kap) k0 Fb0 R0 n HR MA MB).
  intros d Hd. rewrite (HFb d ltac:(lia)). apply (HCy d Hd).
Qed.
Theorem start_okF NB0 KAc KBc k0w jw j0 Fb0 R : Fin R -> Forall (le 2) KAc -> Forall (le 2) KBc ->
  MemoAf p KAc KBc gAn (Z.to_nat NA) -> MemoB0f p KAc KBc gAn gBn (Z.to_nat NB0) ->
  winsB p k0w jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat -> c0B p c K kap gA0 gB0 NA NB0 Fb0 = true ->
  Start p KAc (Z.to_N (G0Z p K kap)) Fb0 R -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N (Fb1Z p c K kap gA0 gB0))
     (WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gK p K (x0N kap) Fb0)) *> R).
Proof.
  intros HR HKA HKB MA MB HW Hk HP HB.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  destruct (kOK_ok p K HK) as (EE & Ea & Eg).
  unfold c0B in HB. repeat (apply andb_prop in HB as [HB ?]).
  repeat match goal with
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  end.
  assert (HF : FreshRun p (x0N kap) (Z.to_N (G0Z p K kap)) Fb0).
  { apply (counter_all p k0w jw kap j0 HW Hk HP O ltac:(lia) (Z.to_N (G0Z p K kap)) Fb0).
    - lia.
    - assumption.
    - rewrite EE. fold (x0N kap). unfold G0Z in *. lia.
    - fold (x0N kap). rewrite Eg. assumption. }
  destruct (z_eq p c gA0 gB0 Hp HgA HgB HC O (fun i (Hi : (i < 0)%nat) => ltac:(lia)) O (le_n O)) as [E0 _].
  pose proof (mmem_S (S p) (eA p (Z.to_nat gA0) (Z.to_nat gB0) 0)) as M. rewrite E0, ECA in M. unfold muZ in M.
  fold (WA p) in M.
  match goal with H : 1 <= WA p - cCA c - 3 * zA p c gA0 gB0 0 |- _ => specialize (M H) end.
  rewrite <- E0 in M at 1. fold (mA p (Z.to_nat gA0) (Z.to_nat gB0) 0) in M.
  pose proof (lin3d32_climb.six_Lp p) as E6. fold (gd p) in E6. fold (gdZ p) in E6.
  pose proof (cycle0_runF p Hp KAc KBc (Z.to_nat gA0) (Z.to_nat gB0) (Z.to_nat NA) HKA HKB (xqN kap) (Z.to_nat NB0) (x0N kap)
                (Z.to_N (G0Z p K kap)) Fb0 R HR MA MB HF) as W.
  rewrite Ea, EUB, EKd, Eg in W. fold (n0Z p K kap) in W.
  set (mm := mA p (Z.to_nat gA0) (Z.to_nat gB0) 0) in *. unfold Fb1Z, y0Z, dBZ in *.
  set (h := WA p - cCA c - 3 * zA p c gA0 gB0 0) in *.
  replace (Z.of_nat (Z.to_nat (n0Z p K kap) - (S mm - Z.to_nat gB0)) - cUB c - cKd c)
    with (n0Z p K kap - (h - gB0) - cUB c - cKd c) in W by (clear - H2 H3 H4 HgB M h mm;lia).
  apply W; (clear - E6 H0 H1 H2 H3 H4 M h mm;lia).
Qed.
Lemma mA0_eq : 1 <= WA p - cCA c - 3 * zA p c gA0 gB0 0 ->
  Z.of_nat (S (mA p gAn gBn 0)) = WA p - cCA c - 3 * zA p c gA0 gB0 0.
Proof.
  intro H. destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  destruct (z_eq p c gA0 gB0 Hp HgA HgB HC O (fun i (Hi : (i < 0)%nat) => ltac:(lia)) O (le_n O)) as [E0 _].
  pose proof (mmem_S (S p) (eA p (Z.to_nat gA0) (Z.to_nat gB0) 0)) as M. rewrite E0, ECA in M. unfold muZ in M.
  fold (WA p) in M. specialize (M H). rewrite <- E0 in M at 1. exact M.
Qed.
End SeqF.
Local Close Scope Z_scope.
Section Inst.
Variables (p : nat) (KAc KBc : list nat) (gA0 gB0 : nat) (gSB gB1 gSA gA1 : N).
Hypothesis RB : forall G X, (gSB <= G)%N ->
  Barr0 (retS KAc ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p)))
       (tc t1 *> [S0]^^(N.to_nat (gB1 + (G - gSB))) *> den X 0inf).
Hypothesis RA : forall G X, (gSA <= G)%N ->
  Barr0 (retS KBc ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
       (tc t1 *> [S0]^^(N.to_nat gA1) *> mk6 *> [S0]^^(N.to_nat G) *> den X 0inf).
Hypothesis EB : N.to_nat gSB = S (mA p gA0 gB0 0).
Hypothesis EgB : N.to_nat gB1 = gB0.
Hypothesis EgA : N.to_nat gA1 = gA0.
Hypothesis HBle : (gB1 <= gSB)%N.
Lemma memoBf_of NB : MemoBf p KAc KBc gA0 gB0 NB.
Proof using RB EB EgB.
  intros n v [X ->] _. pose proof (RB gSB ((S1, 6%N) :: (S0, N.of_nat n) :: X) (N.le_refl _)) as R.
  cbn [den] in R. rewrite Nat2N.id in R.
  replace (N.to_nat (gB1 + (gSB - gSB))) with gB0 in R by (clear - EgB; lia). rewrite EB in R. exact R.
Qed.
Lemma memoB0f_of NB0 : N.to_nat gSB <= NB0 -> MemoB0f p KAc KBc gA0 gB0 NB0.
Proof using RB EB EgB HBle.
  intros H0 n v [X ->] Hn. pose proof (RB (N.of_nat n) X ltac:(clear - H0 Hn; lia)) as R. rewrite Nat2N.id in R.
  replace (N.to_nat (gB1 + (N.of_nat n - gSB))) with (n - (S (mA p gA0 gB0 0) - gB0)) in R by (clear - EB EgB HBle H0 Hn; lia).
  exact R.
Qed.
Lemma memoAf_of NA : N.to_nat gSA <= NA -> MemoAf p KAc KBc gA0 NA.
Proof using RA EgA.
  intros H0 n v [X ->] Hn. pose proof (RA (N.of_nat n) X ltac:(clear - H0 Hn; lia)) as R. rewrite Nat2N.id, EgA in R. exact R.
Qed.
End Inst.
End lin3e25_body.

Module lin3e55_even.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd
 lin3d24_leftend lin3d38_level0 lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3d42_bend lin3e23_body lin3e23_end lin3e25_body lin3e25_stop
 lin3e55_reent.
Definition OffOvf (M : nat) (Hs : list nat) (PE : nat) (G g : N) (a : Z) (g' : nat) : Prop := forall l K rr,
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
    cfgR (ls l K) 2 (enc (phiO M (lin3d44_partial.fresh M)))
         (tc t1 *> [S0]^^(N.to_nat G) *> trainR Hs (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE)))) (WOv PE *> [S0]^^g' *> rr).
Definition OffPass (M : nat) (Hs : list nat) (Pm : nat) (G g : N) (cc : nat) (toks : list nat) : Prop := forall l R,
  cfgR l 2 (enc (phiO M (lin3d44_partial.fresh M)))
       (tc t1 *> [S0]^^(N.to_nat G) *> trainR Hs (Dd *> [S0]^^(N.to_nat g) *> WOv (S Pm) *> [S0]^^cc *> R)) -[tm]->+
  cfgR (ls l toks) 2 (enc (phiO Pm (2 * Lp Pm - 2))) R.
Lemma LpN_nat6 q : N.to_nat (6 * LpN q) = 6 * Lp q.
Proof. rewrite LpN_eq. lia. Qed.
Lemma mshedB_2 q : lin3d42_bend.mshedB q 2 = 6 * Lp q - 1.
Proof. unfold lin3d42_bend.mshedB. pose proof (Lp_pos1 q). lia. Qed.
Section Even.
Variable p : nat.
Hypothesis Hp : 3 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eA := (eA p gA0 gB0).
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation gd := (gd p).
Local Notation fresh := lin3d44_partial.fresh.
Local Notation hc := lin3d32_climb.hc.
Variable k : nat.
Hypothesis Hk : 1 <= k.
Definition LA : side := ls 0inf (dstk (map mA (seq 0 k)) ++ KAc ++ KA).
Definition StopCfg (Fb : N) (R : side) : Q * tape :=
  cfgR LA 2 (enc (phiO (S p) (fresh (S p))))
    (tc t1 *> [S0]^^(Z.to_nat (Uout (S p) + eA k)) *> trainR (hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Lemma walkA Y : (forall i, i < k -> mOK (S p) (eA i) (HA i)) ->
  cfgR (ls 0inf (KAc ++ KA)) 2 (enc (phiO (S p) (fresh (S p)))) (tc t1 *> [S0]^^gA0 *> trainR (map HA (seq 0 k)) Y) -[tm]->*
  cfgR LA 2 (enc (phiO (S p) (fresh (S p)))) (tc t1 *> [S0]^^(Z.to_nat (Uout (S p) + eA k)) *> Y).
Proof using Hp Hk.
  intro HA1.
  pose proof (walk_run (S p) ltac:(lia) (map HA (seq 0 k) ++ []) (eA 0) (ls 0inf (KAc ++ KA)) Y) as W.
  rewrite (wEnd_seq (S p) ltac:(lia) eA HA (eA_S p gA0 gB0) k 0 []) in W.
  rewrite (wMs_seq (S p) ltac:(lia) eA HA (eA_S p gA0 gB0) k 0 []) in W.
  cbn [Nat.add wEnd wMs] in W. rewrite !app_nil_r in W. rewrite <- (gA0_eq p ltac:(lia) gA0 gB0), <- ls_app' in W.
  apply W. rewrite <- (app_nil_r (map _ _)).
  apply (wOK_seq (S p) ltac:(lia) eA HA (eA_S p gA0 gB0) k 0 []).
  - intros i Hi. apply HA1. lia.
  - exact I.
Qed.
Variables (Gs Fb : N) (e st1 st2 : Z) (a1 : Z) (g1 : nat) (GB : N) (e2 st3 : Z) (cc : nat) (toks : list nat).
Let mR : nat := mRe (S p) e (6 * Lp p).
Let n3 : nat := Z.to_nat (a1 - 2).
Let hM : nat := S (lin3s2_train.mmem (p - 1) e2).
Let Fb2 : nat := Z.to_nat (st3 - Kd (p - 1)).
Hypothesis HAff : forall i, i < k -> mOK (S p) (eA i) (HA i).
Hypothesis HGs : Z.of_N Gs = (Uout (S p) + eA k)%Z.
Hypothesis HR1 : reentChk (S p) Gs (6 * LpN p) (6 * LpN (p - 1)) = Some (e, st1).
Hypothesis HO1 : OffOvf (S (S p)) (hc (p - 2)) (2 * p + 4) (Z.to_N (Uout (S (S p)) + st1)) Fb a1 g1.
Hypothesis Ha1 : (5 <= a1)%Z.
Hypothesis HNB : NB <= hd O (map HB (seq 0 (k - 1)) ++ [S mR; n3]).
Hypothesis HBa : forall i, i < k - 1 -> mOK p (eB i) (HB i).
Hypothesis HBs : mOK p (eB (k - 1)) (S mR).
Hypothesis HGB : Z.of_N GB = (Uout p + stepm p (eB (k - 1)) (S mR))%Z.
Hypothesis HBE : bevenChk p GB (Z.to_N (a1 - 2)) = Some (e2, st3).
Hypothesis HNA : NA <= HA 0.
Hypothesis HR2 : reentChk (S p) Gs (6 * LpN p) (N.of_nat hM) = Some (e, st2).
Hypothesis HO2 : OffPass (S (S p)) (hc (p - 1)) (2 * p + 3) (Z.to_N (Uout (S (S p)) + st2)) (N.of_nat Fb2) cc toks.
Hypothesis Hcc : cc <= g1.
Definition EvenEnd (R : side) : Q * tape :=
  cfgR (ls (ls LA [2; 3 + mR]) toks) 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2))) ([S0]^^(g1 - cc) *> R).
Definition X1 (R : side) : side := WOv (2 * p + 4) *> [S0]^^g1 *> R.
Definition Mid (R : side) : Q * tape :=
  lin3w_wipe.CHr 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA) (repeat Tp (S (lin3d42_bend.mshedB p 2)))
    ([S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^Fb2 *> X1 R))).
Lemma even_half1 R : Fin R -> MemoBf p KAc KBc gA0 gB0 NB -> StopCfg Fb R -[tm]->+ Mid R.
Proof using All.
  intros HR MB.
  assert (HX : Fin (X1 R)) by (apply Fin_app, Fin_pow, HR).
  unfold StopCfg. rewrite (hc_p p ltac:(clear - Hp;lia)), (hc_p (p - 1) ltac:(clear - Ha1 Hp;lia)).
  replace (p - 1 - 1) with (p - 2) by lia.
  set (Y := trainR (hc (p - 2)) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
  change (trainR (6 * Lp p :: 6 * Lp (p - 1) :: hc (p - 2)) (Dd *> [S0]^^(N.to_nat Fb) *> R))
    with (trainR [6 * Lp p; 6 * Lp (p - 1)] Y).
  destruct (reent_run (S p) Gs (6 * LpN p) (6 * LpN (p - 1)) e st1 LA Y ltac:(lia) HR1) as (Ee & Est & Hst & W1).
  rewrite !LpN_nat6 in W1. fold mR in W1.
  replace (N.to_nat Gs) with (Z.to_nat (Uout (S p) + eA k)) in W1 by lia.
  unfold LA in W1. rewrite <- ls_app' in W1.
  destruct (HO1 0inf ([2; 3 + mR] ++ dstk (map mA (seq 0 k)) ++ KAc ++ KA) R) as (rho & nE & Ea & W2).
  rewrite Z_N_nat in W2.
  assert (En : 3 + (3 * rho + nE) = n3) by (unfold n3; lia).
  rewrite En in W2. fold (X1 R) in W2. cbn [ls] in W2.
  assert (Eseq : seq 0 k = O :: seq 1 (k - 1)) by (destruct k as [|k']; [lia|]; cbn [seq]; f_equal; f_equal; lia).
  assert (EK : [2; 3 + mR] ++ dstk (map mA (seq 0 k)) ++ KAc ++ KA =
               dstk (mA 0 :: (map mA (seq 1 (k - 1)) ++ [mR])) ++ KAc ++ KA).
  { rewrite app_assoc. f_equal. rewrite <- dstk_snoc'. rewrite Eseq. reflexivity. }
  rewrite EK in W1, W2.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 (k - 1)) ++ [mR]) n3 (X1 R) HKA) as W3.
  assert (ET : map S (map mA (seq 1 (k - 1)) ++ [mR]) ++ [n3] = map HB (seq 0 (k - 1)) ++ [S mR; n3]).
  { rewrite map_app, (seq_map_shift mA (k - 1)), map_map. cbn [map]. rewrite <- app_assoc. reflexivity. }
  rewrite ET in W3.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; n3]) (X1 R))) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; n3]) (X1 R))).
  { destruct (map HB (seq 0 (k - 1)) ++ [S mR; n3]) as [|h T] eqn:EL.
    - destruct (map HB (seq 0 (k - 1))); discriminate.
    - cbn [hd] in HNB. cbn [trainR]. exact (MB h (trainR T (X1 R)) (Fin_trainR T _ HX) HNB). }
  pose proof (walk_seq p ltac:(clear - Hp;lia) eB HB (eB_S p gA0 gB0) (k - 1) (S mR) (ls 0inf (KBc ++ KA)) (trainR [n3] (X1 R)) HBa HBs) as W5.
  rewrite <- (gB0_eq p ltac:(lia) gA0 gB0) in W5.
  replace (S (k - 1)) with k in W5 by (clear - Ha1 Hk;lia).
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 k)) with (map mB (seq 0 k)) in W5.
  rewrite <- ls_app', <- trainR_app, <- app_assoc in W5. cbn [app] in W5.
  destruct (beven_run p GB (Z.to_N (a1 - 2)) e2 st3 (ls 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA)) 2 (X1 R) HBE)
    as (p' & EP & Hp' & Ee2 & Est3 & HKd & W6).
  assert (EP1 : S p' = p - 1) by lia. rewrite EP1 in W6.
  replace (N.to_nat (Z.to_N (a1 - 2))) with n3 in W6 by (unfold n3; lia).
  replace (N.to_nat GB) with (Z.to_nat (Uout p + stepm p (eB (k - 1)) (S mR))) in W6 by lia.
  cbn [trainR] in W5.
  eapply progress_trans; [exact W1|].
  eapply progress_trans; [exact W2|].
  eapply progress_evstep_trans; [exact W3|].
  eapply evstep_trans; [exact W4|].
  eapply evstep_trans; [exact W5|].
  apply progress_evstep. exact W6.
Qed.
Lemma even_half2 R : Fin R -> MemoAf p KAc KBc gA0 NA -> Mid R -[tm]->+ EvenEnd R.
Proof using All.
  intros HR MA.
  assert (HX : Fin (X1 R)) by (apply Fin_app, Fin_pow, HR).
  assert (Eseq : seq 0 k = O :: seq 1 (k - 1)) by (destruct k as [|k']; [lia|]; cbn [seq]; f_equal; f_equal; lia).
  unfold Mid.
  set (Y := trainR (hc (p - 1)) (Dd *> [S0]^^Fb2 *> X1 R)).
  assert (EY : [S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
                 (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^Fb2 *> X1 R)) = [S0] *> trainR [hM] Y).
  { cbn [map trainR]. rewrite (rs_tl0_rep 6). change Ddeath with Dd. rewrite death_tail. reflexivity. }
  rewrite EY. rewrite Eseq. cbn [map].
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 (k - 1))) (lin3d42_bend.mshedB p 2) ([S0] *> trainR [hM] Y) HKB) as W7.
  rewrite mshedB_2 in W7 |- *.
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  change (6 * Lp p) with gd in W7 |- *.
  rewrite trainR_snoc0 in W7 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 (k - 1))) ++ [gd]) (trainR [hM] Y))).
  { apply Fin_trainR, Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  pose proof (walkA (trainR [gd; hM] Y) HAff) as W9.
  rewrite Eseq in W9. cbn [map trainR] in W9.
  rewrite (map_map mB S) in W7, W8.
  change (fun i => S (mB i)) with HA in W7, W8.
  change (S (mB 0)) with (HA 0) in W7.
  rewrite trainR_app in W7, W8. cbn [trainR] in W7, W8.
  destruct (reent_run (S p) Gs (6 * LpN p) (N.of_nat hM) e st2 LA Y ltac:(lia) HR2) as (Ee & Est & Hst & W10).
  rewrite LpN_nat6, Nat2N.id in W10. fold mR in W10.
  replace (N.to_nat Gs) with (Z.to_nat (Uout (S p) + eA k)) in W10 by lia.
  change (6 * Lp p) with gd in W10. cbn [trainR] in W10.
  pose proof (HO2 (ls LA [2; 3 + mR]) ([S0]^^(g1 - cc) *> R)) as W11.
  rewrite Z_N_nat, Nat2N.id in W11.
  replace (2 * p + 4) with (S (2 * p + 3)) in * by lia.
  assert (EX : X1 R = WOv (S (2 * p + 3)) *> [S0]^^cc *> [S0]^^(g1 - cc) *> R).
  { unfold X1. replace (2 * p + 4) with (S (2 * p + 3)) by lia.
    replace g1 with (cc + (g1 - cc)) at 1 by (clear - Ha1 Hcc;lia). rewrite lpow_add, Str_app_assoc. reflexivity. }
  subst Y. rewrite EX in W7, W8, W9, W10 |- *.
  eapply progress_evstep_trans; [exact W7|].
  eapply evstep_trans; [exact W8|].
  eapply evstep_trans; [exact W9|].
  apply progress_evstep.
  eapply progress_trans; [exact W10|].
  exact W11.
Qed.
Theorem even_stop R : Fin R -> MemoAf p KAc KBc gA0 NA -> MemoBf p KAc KBc gA0 gB0 NB ->
  StopCfg Fb R -[tm]->+ EvenEnd R.
Proof using All.
  intros HR MA MB. eapply progress_trans; [exact (even_half1 R HR MB) | exact (even_half2 R HR MA)].
Qed.
End Even.
End lin3e55_even.

Module lin3e57_ev.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_lock
 lin3d20_noexit lin3d25_comp lin3d25_train lin3d26_debris lin3d44_partial lin3d27_death lin3d28_dd lin3d24_leftend lin3d38_level0 lin3m1_shed
 lin3e23_body.
Theorem child_die p s (y : Z) G K1 n R : 1 <= p -> s <= 2 * Lp (S p) -> Forall (le 2) K1 ->
  Z.of_nat G = (UO (S p) t1 s + y)%Z -> (0 <= Uout p + y - Kturn p)%Z -> (Kd p <= y - Kturn p)%Z ->
  cfgR (ls 0inf (K1 ++ KA)) n (enc (phiO (S p) s)) (tc t1 *> [S0]^^G *> R) -[tm]->+
  Barr0 (retS K1 ([S0]^^(S (mS s n)) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(Z.to_nat (y - Kturn p - Kd p)) *> R))).
Proof.
  intros Hp Hs HK HG Hh HKd.
  set (h := Z.to_nat (Uout p + y - Kturn p)).
  pose proof (shed_x p s y G h (ls 0inf (K1 ++ KA)) n R Hp Hs HG ltac:(unfold h; lia)) as W1.
  pose proof (death_walk p 0inf [] (K1 ++ KA) [mS s n] 2 h R Hp (Forall_nil _) ltac:(unfold h; lia)) as W2.
  cbn [app] in W2.
  assert (EW : wlist [mS s n] p 2 = mS s n :: Mdeath p 2) by reflexivity.
  rewrite EW in W2. cbn [hd tl lin3w_episodes.fw] in W2.
  rewrite (rs_tl0_rep 6) in W2. change lin3d27_death.Ddeath with Dd in W2. rewrite death_tail in W2.
  replace (Z.to_nat (Z.of_nat h - Uout p - Kd p)) with (Z.to_nat (y - Kturn p - Kd p)) in W2 by (unfold h; lia).
  set (Y := trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(Z.to_nat (y - Kturn p - Kd p)) *> R)) in *.
  pose proof (ret_run K1 (repeat Tp (S (mS s n))) ([S0] *> Y) HK eq_refl) as W3. rewrite rs_tl0_rep in W3.
  assert (E0 : [S0]^^(mS s n) *> [S0] *> Y = [S0]^^(S (mS s n)) *> Y).
  { change ([S0] *> Y) with (S0 >> Y). rewrite lin3w_episodes.zeros_snoc'. reflexivity. }
  rewrite E0 in W3.
  eapply progress_trans; [exact W1|].
  eapply progress_trans; [exact W2|].
  exact W3.
Qed.
Theorem child_comp1 P (e : Z) s0 n s G H h l0 r : 2 <= P -> s0 <= 2 * Lp P -> (e <= - Tthr P)%Z -> (e mod 4 = 1)%Z ->
  1 <= s <= 2 * Lp P -> UO P t1 s = (1 - e)%Z -> UO P t1 (s - 1) = (- 3 - e)%Z -> lin3d20_noexit.C1at (phiO P (s - 1)) ->
  Z.of_nat G = (UO P t1 s0 + e)%Z -> Z.of_nat H = Hblank P e 1 h ->
  exists m, (Z.of_nat (m + 4) = Vreg P n s0 - 3 * e + Fc P + 24)%Z /\
    cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (ls l0 [2; 3 + m]) 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^h *> r).
Proof.
  intros HP Hs0 Hc Hm4 Hs HU1 HU0 HC1 HG HH.
  assert (Hneg : (e < 0)%Z) by (unfold Tthr, lin3d14_kappa.e in Hc; lia).
  destruct (first_contact P t1 s0 e (or_intror eq_refl) Hs0 Hneg ltac:(lia)) as (s' & Hs' & Hg & HU1' & HR).
  destruct (Ul_phiO_mod4 P t1 s' (or_intror eq_refl) ltac:(lia)) as [k Hk].
  assert (HUs' : UO P t1 s' = (1 - e)%Z).
  { lia. }
  assert (Es : s' = s).
  { apply (contact_unique P s' s (1 - e)); try (clear - HU0 HU1 HU1' HUs' Hg Hs Hs' Hs0;lia). }
  subst s'.
  assert (HT : (Tthr P + 1 <= UO P t1 s)%Z) by lia.
  assert (Hused : Z.of_nat (usedF (FO P t1) s0 (s0 - s)) = (UO P t1 s0 - UO P t1 s)%Z)
    by (rewrite usedF_UO by (clear - Hg Hs Hs0;lia); replace (s0 - (s0 - s)) with s by (clear - Hg Hs Hs';lia); reflexivity).
  destruct (gap1_C1_reentry P s HP ltac:(lia) HT HR HC1) as (E & a & N & s2 & u & Ha & HE & _ & Hs2 & HI).
  pose proof (lin3d9_t1.t1_g1_out (enc (phiO P s)) _ E a HR ltac:(rewrite HE; reflexivity) Ha) as HM.
  destruct (comp_law_exact P s 1 l0 (3 * (s0 - s) + n) _ N s2 u h r ltac:(clear - HP Hg;lia) ltac:(clear - Hg Hs Hs';lia) ltac:(clear - Hg;lia) HR
              ltac:(exact HM) HI ltac:(clear - Hg Hs2;lia)) as (H' & HH' & Hrun & Hlaw).
  assert (HV := Vreg_jump P n s0 s ltac:(lia) Hs0).
  exists (3 + (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n))))).
  split.
  { assert (Hd : (M1pos P (3 * (s0 - s) + n) s 1 - Vreg P (3 * (s0 - s) + n) s = 1 - UO P t1 s)%Z)
      by (unfold M1pos, Vreg; lia).
    rewrite Hd, HV in Hlaw. change (gterm 1) with 24%Z in Hlaw.
    revert Hlaw HU1. generalize (Vreg P n s0) (Fc P) (UO P t1 s). intros V F U Hlaw HU. lia. }
  assert (EG : G = usedF (FO P t1) s0 (s0 - s) + 1) by lia. subst G.
  assert (EH : H' = H) by (rewrite HU1 in HH'; replace (Z.of_nat 1 - (1 - e))%Z with e in HH' by (clear - Hg;lia); (clear - HH HH' Hg;lia)).
  subst H'.
  rewrite <- shed_base_ls. apply jump_then; [lia | lia | exact Hrun].
Qed.
End lin3e57_ev.
