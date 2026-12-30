(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_r14_win d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi e15_to_e17_bval e22_aend_to_aend e22_to_e57_ev
 e25_to_e67_next e35_to_e702_origin e63_to_e72_lev e68_to_e70_alg e9_to_e16_pi.
From L3 Require lin3e17_word lin3e19_can.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e72_word.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e69_stop lin3d32_rho lin3d32_climb.
Local Open Scope N_scope.
Lemma rhoT_word w : okW w -> rhoT w = Some (Z.of_N (valW w), Z.of_N (LpN (length w))).
Proof.
  intro H. destruct (okGS_complete _ (okW_okG w H)) as (l & s & E).
  destruct (okGS_ok _ _ _ E) as (_ & _ & EL & B). rewrite (idx_okW w H) in B.
  unfold rhoT. rewrite E. f_equal. f_equal; lia.
Qed.
Lemma hasBp_NF w : NF w -> hasBp w = false.
Proof.
  induction 1 as [|x v Hx _ IH]; [reflexivity|]. unfold hasBp in *. cbn [existsb]. rewrite IH.
  destruct x; try discriminate; reflexivity.
Qed.
Lemma Ud_NF w : NF w -> Ud (length w) 1 w (Z.of_N (valW w)) (Z.of_N (LpN (length w))) = Z.of_N (Tv w).
Proof.
  intro H. unfold Ud. cbn [Nat.eqb]. pose proof (T_rel w) as E1. pose proof (lin3s7_cells.cellsW_sD w) as E2.
  rewrite (lin3r20_jumpc.nfrz_NF w H) in E2. pose proof (lin3r20_round.dsum_dg w) as E3. lia.
Qed.
Local Open Scope Z_scope.
Theorem climb_word P w (f : Z) : NF w -> okW w -> length w = P -> f = - Z.of_N (Tv w) ->
  firstOK P f (cand P f) = Some (1%nat, w ++ [pD]).
Proof.
  intros HN HO HL Ef. subst P. unfold cand. cbv zeta.
  assert (ET : f mod 4 - f = Z.of_N (Tv w)).
  { destruct (lin3s7_blk.Tv_div4 w) as [q E]. rewrite Ef, E, N2Z.inj_mul.
    replace (- (Z.of_N 4 * Z.of_N q)) with (- Z.of_N q * 4) by ring. rewrite Z_mod_mult. ring. }
  rewrite ET. unfold candidate at 1. destruct (Z.ltb_spec (Z.of_N (Tv w)) 0); [lia|].
  rewrite N2Z.id, lin3z09_word.digits_eq, N.div_small by (pose proof (Tv_bnd w); lia).
  rewrite (lin3e22_climb.lowW_Tv w HN). change (0 <=? 1)%N with true. cbn [N.to_nat Nat.sub app firstOK].
  assert (EC : contactChk (length w) f 1 w = true /\ gapOf (length w) f 1 w = 0%nat).
  { unfold contactChk, gapOf. rewrite (rhoT_word w HO), Nat.eqb_refl, (hasBp_NF w HN). cbn [Nat.leb negb andb].
    rewrite (Ud_NF w HN), Ef.
    replace (Z.of_N (Tv w) + - Z.of_N (Tv w)) with 0 by lia. split; reflexivity. }
  destruct EC as [EC EG]. rewrite EC, EG. unfold outW, rnd. cbn [Nat.eqb].
  rewrite (lin3e17_word.rndc_NF_nc w HN [pC] true [pD] true eq_refl). cbn [andb Nat.leb].
  rewrite (rhoT_word (w ++ [pD]) (lin3e19_can.okW_snocD w 1 HN HO)). reflexivity.
Qed.
Theorem climb_one P w (f H : Z) o : NF w -> okW w -> length w = P -> f = - Z.of_N (Tv w) -> 4 <= H ->
  climbChk P f [H] o = Some (S P, 4 * f + H - 4, (1%nat, w ++ [pD])).
Proof.
  intros HN HO HL Ef HH. destruct (Tv_div4 w) as [q Eq].
  cbn [climbChk]. rewrite (climb_word P w f HN HO HL Ef).
  replace (f <=? 2) with true by (symmetry; apply Z.leb_le; lia).
  replace (Z.even f) with true by (rewrite Ef, Eq, N2Z.inj_mul;
    replace (- (Z.of_N 4 * Z.of_N q)) with (2 * (- 2 * Z.of_N q)) by ring; rewrite Z.even_mul; reflexivity).
  replace (4 <=? H) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.
Local Open Scope N_scope.
Definition cw (m0 t r : nat) : list ps := [pD; pB] ++ repeat pD m0 ++ Uw t ++ rp pB pD (S r).
Lemma cw_len m0 t r : length (cw m0 t r) = (m0 + 2 * t + 2 * r + 7)%nat.
Proof. unfold cw, Uw. rewrite !length_app, repeat_length, !rp_len. cbn [length]. lia. Qed.
Lemma cw_gdb m0 t r : gdb (cw m0 t r) = true.
Proof.
  unfold cw, Uw. rewrite <- !app_assoc. cbn [app].
  apply gdb_cons; [tauto|]. apply gdb_cons; [tauto|]. apply gdb_repeat; [tauto|].
  apply gdb_cons; [tauto|]. apply gdb_cons; [tauto|]. apply gdb_pair; [reflexivity|].
  change (gdb (pA :: pB :: pD :: rp pB pD r) = true).
  cbn [gdb]. rewrite <- (app_nil_r (rp pB pD r)), (gdb_pair pB pD r [] eq_refl eq_refl). reflexivity.
Qed.
Lemma cw_Tv m0 t r :
  15 * Tv (cw m0 t r) + 32 = 30 * 4 ^ N.of_nat (m0 + 2 * t + 2 * r + 6) + 22272 * (16 ^ N.of_nat t * 16 ^ N.of_nat r) + 320 * 16 ^ N.of_nat r.
Proof.
  assert (E : 15 * Tv (rp pB pD (S r)) + 32 = 512 * 16 ^ N.of_nat r).
  { change (rp pB pD (S r)) with ([pB; pD] ++ rp pB pD r).
    rewrite <- (app_nil_r (rp pB pD r)), <- (N.add_0_r (512 * _)). apply pair_Tv; reflexivity. }
  assert (L : length (repeat pD m0 ++ Uw t ++ rp pB pD (S r)) = (m0 + 2 * t + 2 * r + 5)%nat).
  { unfold Uw. rewrite !length_app, repeat_length, !rp_len. cbn [length]. lia. }
  unfold cw. rewrite Tv_app, L, Tv_runD, Tv_app, rp_len, p4_2, (Nat2N.inj_succ r), N.pow_succ_r'.
  replace (m0 + 2 * t + 2 * r + 6)%nat with (S (m0 + 2 * t + 2 * r + 5)) by lia.
  rewrite pow4_S. change (Tv [pD; pB]) with 8. pose proof (Tv_Uw t). nia.
Qed.
Definition txW (r : nat) : list ps := [pA; pC; pA; pC] ++ rp pD pB r ++ [pD; pD].
Lemma txW_len r : length (txW r) = (2 * r + 6)%nat.
Proof. unfold txW. rewrite !length_app, rp_len. cbn [length]. lia. Qed.
Lemma txW_Tv r : 15 * Tv (txW r) + 128 = 212288 * 16 ^ N.of_nat r.
Proof. rewrite <- (N.add_0_r (212288 * _)). apply pair_Tv; reflexivity. Qed.
Definition txV (r : nat) : list ps := [pA; pC] ++ rp pD pB r ++ [pD; pD].
Lemma txV_ok r : gdb (pC :: txV r) = true /\ length (txV r) = (2 * r + 4)%nat /\ txW r = [pA] ++ pC :: txV r.
Proof.
  split; [|split; [|reflexivity]].
  - apply gdb_cons; [tauto|]. unfold txV. cbn [app]. cbn [gdb]. rewrite (gdb_pair pD pB r [pD; pD]) by reflexivity. reflexivity.
  - unfold txV. rewrite !length_app, rp_len. cbn [length]. lia.
Qed.
Lemma mod_pow_le T n m : (n <= m)%nat -> (T mod 4 ^ N.of_nat m) mod 4 ^ N.of_nat n = T mod 4 ^ N.of_nat n.
Proof.
  intro H. replace m with (n + (m - n))%nat at 1 by lia. rewrite lin3e19_can.p4_add, N.Div0.mod_mul_r.
  rewrite (N.mul_comm (4 ^ N.of_nat n)), N.Div0.mod_add. apply N.Div0.mod_mod.
Qed.
Lemma win_mod T n u x v : T mod 4 ^ N.of_nat (S n) = Tv (u ++ x :: v) -> (S (length v) <= n)%nat -> NF (x :: v) -> x <> pA ->
  lowW T (S (length v)) = x :: v /\ negb ((T / 4 ^ N.of_nat (S (length v))) mod 4 =? 3) = true.
Proof.
  intros HT Hl HN Hx. rewrite <- (lin3r14_win.lowW_mod T _ (S n)), <- (lin3r14_win.digit_mod T _ (S n)), HT by lia.
  apply win_low; assumption.
Qed.
(* The pass uses only the high digit and a low window. The value check
   is exact even though the two observations omit the middle digits. *)
Definition passWord n Y h t :=
  let x := Z.to_N Y in
  lin3e17_abs.tchk (S n) Y = true /\ (length t <= n)%nat /\
  lowW x (length t) = t /\ lowW x (S n) = h :: lowW x n.
Lemma passWord_read n j Y h t : nfz h = true -> NF t -> length t = j -> (j <= n)%nat ->
  (Z.of_N (tdg h) * 4 ^ Z.of_nat (S n) <= Y < (Z.of_N (tdg h) + 1) * 4 ^ Z.of_nat (S n))%Z ->
  Z.to_N Y mod 4 ^ N.of_nat (S j) = Tv t -> passWord n Y h t.
Proof.
  intros Hh Ht L B R C. rewrite <- (lin3e29_chain.p4_Z (S n)) in R.
  unfold passWord. set (q := 4 ^ N.of_nat (S n)) in *. set (x := Z.to_N Y) in *.
  assert (H0 : (0 <= Y)%Z) by nia.
  assert (D : tdg h * q <= x < (tdg h + 1) * q).
  { unfold x. split; [apply N2Z.inj_le|apply N2Z.inj_lt]; rewrite N2Z.inj_mul, Z2N.id by lia.
    - exact (proj1 R).
    - rewrite N2Z.inj_add. exact (proj2 R). }
  assert (E : pairOf ((x / q) mod 4) = h).
  { replace (x / q) with (tdg h) by (apply (N.div_unique _ _ _ (x - tdg h * q)); nia).
    rewrite N.mod_small by (destruct h; cbn; lia). apply pairOf_tdg. exact Hh. }
  rewrite L. split.
  - pose proof (mod_pow_le x 1 (S j) ltac:(lia)) as H4.
    change (4 ^ N.of_nat 1) with 4 in H4. rewrite C, Tv_mod4 in H4.
    replace Y with (Z.of_N x) by (unfold x; lia). apply lin3e22_climb.tchk_N; [symmetry; exact H4|].
    rewrite pow4_S. fold q. eapply N.lt_le_trans; [exact (proj2 D)|].
    apply N.mul_le_mono_r. clear. destruct h; cbn; lia.
  - split; [exact B|]. split.
    + rewrite lin3r20_jumpc.lowW_mod, C. exact (lowW_eq _ [] _ Ht L).
    + rewrite lowW_S. fold q. now rewrite E.
Qed.
Lemma passWord_ok n j Y h a x v g :
  passWord n Y h (a :: x :: v) -> gdb (x :: v) = true -> x <> pA -> S (length v) = j ->
  4 * N.of_nat (S n) + 7 <= 4 ^ N.of_nat j -> 5 <= g ->
  lin3e19_can.passWindow (S n) j Y g = true.
Proof.
  intros (T & L & W & _) G X <- Sg Hg. cbn [length] in L, W.
  apply (f_equal (@tl ps)) in W. change (lowW (Z.to_N Y) (S (length v)) = x :: v) in W.
  assert (D : (Z.to_N Y / 4 ^ N.of_nat (S (length v))) mod 4 <> 3).
  { intro E. rewrite lowW_S, E in W. apply X. change (pA :: lowW (Z.to_N Y) (length v) = x :: v) in W. congruence. }
  unfold lin3e19_can.passWindow. rewrite T, W, (proj2 (proj2 (gdb_ok _ G))), (proj2 (N.eqb_neq _ _) D).
  rewrite !andb_true_iff, !Nat.leb_le, !N.leb_le. repeat split; lia.
Qed.
Local Open Scope Z_scope.
Lemma p4_NZ n : Z.of_N (4 ^ N.of_nat n) = 4 ^ Z.of_nat n.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Lemma p16_NZ n : Z.of_N (16 ^ N.of_nat n) = 16 ^ Z.of_nat n.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Lemma p4_dvd n m : (n <= m)%nat -> (4 ^ Z.of_nat n | 4 ^ Z.of_nat m).
Proof. intro H. exists (4 ^ Z.of_nat (m - n)). rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma cong_mod T n w : 0 <= T -> length w = n -> (4 ^ Z.of_nat (S n) | 15 * (T - Z.of_N (Tv w))) ->
  (Z.to_N T mod 4 ^ N.of_nat (S n))%N = Tv w.
Proof.
  intros HT Hl HD.
  assert (HR : Znumtheory.rel_prime (4 ^ Z.of_nat (S n)) 15).
  { apply Znumtheory.rel_prime_sym, Zpow_facts.rel_prime_Zpower_r; [lia|]. apply Znumtheory.Zgcd_1_rel_prime. reflexivity. }
  destruct (Znumtheory.Gauss _ _ _ HD HR) as [U EU].
  pose proof (Tv_bnd w) as HB. rewrite Hl in HB.
  assert (EM : T mod 4 ^ Z.of_nat (S n) = Z.of_N (Tv w)).
  { replace T with (Z.of_N (Tv w) + U * 4 ^ Z.of_nat (S n)) by lia. rewrite Z_mod_plus_full. apply Z.mod_small.
    rewrite <- p4_NZ. lia. }
  apply N2Z.inj. rewrite N2Z.inj_mod, p4_NZ, Z2N.id by lia. exact EM.
Qed.
End lin3e72_word.

Module lin3e72_num.
Import lin3b1_jump lin3d25_window lin3e19_cert lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock
 lin3e69_lci lin3e69_easy lin3e69_seq lin3e35_kap lin3e35_cst lin3m3_reent lin3m3_beven lin3e55_off lin3e69_stop lin3e69_size lin3e55_chk lin3e70_chk
 lin3e72_lev.
Local Open Scope Z_scope.
Lemma mul_ge21 a E : 21 <= a -> 0 <= E -> 21 * E <= a * E.
Proof. intros. nia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Lemma Hm1 : (1 <= m0)%nat. Proof. lia. Qed.
Lemma lvE_pa : Z.of_nat p = 46 * a + 12 /\ 21 <= a.
Proof.
  split; [exact (lev_pa m0 l Hm1 HN HL)|]. pose proof (LpN_ge21 m0 Hm) as H. pose proof (LpN_eq m0) as EL. unfold aL. lia.
Qed.
Lemma lvE_p3 : (59 <= p)%nat. Proof. destruct lvE_pa. lia. Qed.
Lemma lvE_L : LN_ p = 4 * Lm + 1 /\ LN_ (S p) = 16 * Lm + 5 /\ LN_ (S (S p)) = 64 * Lm + 21 /\ 4 ^ Z.of_nat p = 3 * Lm + 1 /\ 1 <= Lm.
Proof.
  pose proof lvE_p3 as Hp. assert (EL : LN_ p = 4 * Lm + 1).
  { replace p with (S (p - 1)) at 1 by lia. apply LN_S. }
  rewrite !LN_S, EL. pose proof (lin3e17_law.LpN_Z (p - 1)) as E4. replace (S (p - 1)) with p in E4 by lia.
  pose proof (LpN_pos (p - 1)). unfold LN_ in *. repeat split; lia.
Qed.
Lemma lvE_La : 15 * Z.of_nat p <= Lm.
Proof. pose proof lvE_p3 as Hp. pose proof (LpN_16 (p - 1) ltac:(lia)). pose proof (LpN_lin (p - 1)). unfold LN_. lia. Qed.
Theorem cstE :
  UoN (p - 1) = 6 * Lm - 2 /\ UoN p = 24 * Lm + 4 /\ UoN (S p) = 96 * Lm + 24 /\ UoN (S (S p)) = 384 * Lm + 120 /\
  lin3d39_inst.betaN (S p) = - 9 * Z.of_nat p - 10 /\ lin3d39_inst.cAN (p - 1) = 9 * Z.of_nat p + 2 /\
  lin3d39_inst.cAN (S (S p)) = 9 * Z.of_nat p + 26 /\ TN (S (S p)) = 3 * Z.of_nat p + 8 /\ TN (p - 1) = 3 * Z.of_nat p /\
  lin3s2_train.pw2 (p - 1) = 6 * Lm + 2 /\ lin3s2_train.pw2 (S (S p)) = 384 * Lm + 128 /\
  lin3m2_rcfg.KturnF (p - 1) = 6 * Lm - 2 /\ KdmE p = 2 * Lm - 3 * Z.of_nat p + 4 /\
  lin3d39_inst.c1N (S p) = 3 * Z.of_nat p + 6 /\ (forall e, mRzF p e = 24 * Lm - 45 * Z.of_nat p - 55 - 15 * e).
Proof.
  pose proof lvE_p3 as Hp. destruct lvE_L as (L0 & L1 & L2 & _).
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
  rewrite (UoN_k (p - 1)), (UoN_k p), (UoN_k (S p)), (UoN_k (S (S p))) by lia.
  rewrite betaN_k, !cAN_k, !TN_k, !pw2_k, KturnF_k. unfold KdmE. rewrite (KdC_k (p - 1)) by lia. rewrite c1N_k.
  replace (S (p - 1)) with p by lia. rewrite A1, A2, A3, A4, A5, A6, A7, A8, L0, L1, L2.
  repeat split; try lia. intro e. rewrite (mRzF_k p e) by lia. rewrite A5, L0. lia.
Qed.
Theorem z15 : 15 * z = - 1392 * E - 90 * Lm - 2310 * a - 708 /\ 64 * ((3 * a + 1) * E) = 3 * Lm + 1 /\ 1 <= E /\ 4096 * E <= 3 * Lm + 1.
Proof.
  destruct (z_closed m0 l Hm1 HN HL k) as [A1 _]. destruct (pw_k m0 l Hm1 HN HL) as [_ Pe]. specialize (Pe He).
  destruct lvE_L as (L0 & _). destruct lvE_pa as [_ A21]. rewrite L0 in Pe.
  assert (E1 : 1 <= E) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (EE := E) in *. set (ae := a * EE) in *.
  replace ((3 * a + 1) * EE) with (3 * ae + EE) in * by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * EE) with (- 3312 * EE - 5760 * ae) in A1 by (unfold ae; ring).
  assert (AE : 21 * EE <= ae) by (unfold ae; apply mul_ge21; lia).
  clearbody EE ae. repeat split; lia.
Qed.
Lemma z_bd : - 61 * Lm - 1540 * a - 480 <= 10 * z /\ z <= - 6 * Lm - 154 * a - 140.
Proof. destruct z15 as (Z1 & _ & E1 & E2). destruct lvE_L as (_ & _ & _ & _ & HL1). lia. Qed.
Theorem eE_val : eE p c k gA gB = z /\ Z.of_N (GsF p c k gA gB) = 96 * Lm + 24 + z.
Proof.
  destruct (levC m0 l Hm1 HN HL) as (EUA & _). destruct cstE as (_ & _ & U1 & _). destruct lvE_L as (L0 & _).
  destruct z_bd as [Z0 Z1]. pose proof lvE_La as La. destruct lvE_pa as [Pa _]. unfold eE, GsF. rewrite EUA, U1, L0. lia.
Qed.
Lemma zB_pred : 4 * zB p c gA gB (k - 1) = - 234 - 770 * a - 96 * Lm - 24 - z.
Proof.
  pose proof (kOf_ge2 m0 l Hm1 HN HL) as Hk. destruct (z_closed m0 l Hm1 HN HL (k - 1)) as [A1 B1].
  destruct (z_closed m0 l Hm1 HN HL k) as [A2 _]. destruct lvE_L as (L0 & _).
  replace (Z.of_nat k) with (Z.succ (Z.of_nat (k - 1))) in A2 by lia. rewrite Z.pow_succ_r in A2 by lia.
  rewrite B1, L0. set (EE := 16 ^ Z.of_nat (k - 1)) in *. set (ae := a * EE) in *.
  replace (- (3312 + 5760 * a) * EE) with (- 3312 * EE - 5760 * ae) in A1 by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * (16 * EE)) with (- 52992 * EE - 92160 * ae) in A2 by (unfold ae; ring).
  set (z1 := zA p c gA gB (k - 1)) in *. set (zz := z) in *. clearbody EE ae z1 zz. lia.
Qed.
Theorem numE :
  mRE p c k gA gB = 24 * Lm - 2070 * a - 595 - 15 * z /\
  eBpF p c k gA gB (eE p c k gA gB) = - 16 * z - 96 * Lm - 2426 * a - 738 /\
  e2E p c k gA gB = - 16 * z - 102 * Lm - 2426 * a - 736 /\
  Z.of_N (hME p c k gA gB) = 48 * z + 312 * Lm + 6864 * a + 2100 /\
  (forall h, st3E p c k gA gB h = - 64 * z - 414 * Lm - 9290 * a - 2836 + Z.of_N h) /\
  st2E p c k gA gB = 64 * z + 24 * Lm + 8934 * a + 2602 /\
  Z.of_N (G2E p c k gA gB) = 64 * z + 408 * Lm + 8934 * a + 2722 /\
  KdmE p = 2 * Lm - 138 * a - 32.
Proof.
  destruct cstE as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KD & C1 & MR).
  destruct eE_val as [EE EG]. destruct lvE_pa as [Pa A21]. destruct lvE_L as (L0 & L1 & L2 & F4 & HL1).
  destruct (levC m0 l Hm1 HN HL) as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct z_bd as [Z0 Z1]. pose proof zB_pred as ZB. pose proof lvE_La as La.
  assert (M1 : mRE p c k gA gB = 24 * Lm - 2070 * a - 595 - 15 * z) by (unfold mRE; rewrite MR, EE; lia).
  assert (M2 : eBpF p c k gA gB (eE p c k gA gB) = - 16 * z - 96 * Lm - 2426 * a - 738).
  { unfold eBpF. rewrite MR, EE, ECB, EWB, L0. lia. }
  assert (M3 : e2E p c k gA gB = - 16 * z - 102 * Lm - 2426 * a - 736).
  { unfold e2E, GBE, GBF. rewrite M2, EUB, U1, KT, L0. lia. }
  assert (M4 : Z.of_N (hME p c k gA gB) = 48 * z + 312 * Lm + 6864 * a + 2100).
  { unfold hME, hMzF, mmemZ. rewrite M3, W0, C0. lia. }
  assert (M5 : forall h, st3E p c k gA gB h = - 64 * z - 414 * Lm - 9290 * a - 2836 + Z.of_N h).
  { intro h. unfold st3E, lin3s2_train.stepZ. rewrite M3, W0, C0. lia. }
  assert (M6 : st2E p c k gA gB = 64 * z + 24 * Lm + 8934 * a + 2602).
  { unfold st2E, lin3s2_train.stepZ, cstepN. rewrite M4, EE, B1, W3, C3, N2Z.inj_mul, LpF_Z, L0. change (Z.of_N 6) with 6. lia. }
  repeat split; try assumption; try lia.
  unfold G2E, G1F. rewrite M6, U3. lia.
Qed.
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation EV := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Theorem frE : Ev (frW M2) = 192 * Lm - 138 * a + 10 /\ Z.of_N (lin3s7_blk.cellsW (frW M2)) = Z.of_nat p + 4.
Proof.
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (_ & _ & _ & _ & _ & _ & _ & A8 & _ & _ & _ & _ & EF).
  destruct lvE_L as (_ & _ & _ & F4 & _). pose proof (lev_a4 m0 l Hm1 HN HL) as A4.
  unfold frW. rewrite blkFast_eq, lin3e0_fastphi.LpF_eq. split.
  - rewrite EF, <- A4. replace (Z.of_nat (p + 3)) with (Z.of_nat p + 3) by lia. rewrite Z.pow_add_r, F4 by lia. change (4 ^ 3) with 64. lia.
  - exact A8.
Qed.
Theorem tailE :
  (T0F M2 G2 mod 4 =? 0) = false /\
  T0F M2 G2 = - 64 * z - 216 * Lm - 9072 * a - 2710 /\
  tq (tailF M2 p G2) = (p - 1)%nat /\ tM (tailF M2 p G2) = S M2 /\
  tT (tailF M2 p G2) = - 256 * z - 870 * Lm - 36288 * a - 10842 /\
  Z.of_N (tG (tailF M2 p G2)) = 6 * Lm - 4 /\
  tS (tailF M2 p G2) = 64 * z + 408 * Lm + 8980 * a + 2744.
Proof.
  destruct frE as [EF EC]. destruct numE as (_ & _ & _ & _ & _ & _ & EG & _). destruct lvE_pa as [Pa A21].
  destruct lvE_L as (_ & _ & _ & _ & HL1). destruct z_bd as [Z0 Z1]. pose proof lvE_La as La.
  assert (ET : T0F M2 G2 = - 64 * z - 216 * Lm - 9072 * a - 2710) by (unfold T0F; rewrite EF; lia).
  assert (EM : (T0F M2 G2 mod 4 =? 0) = false).
  { apply Z.eqb_neq. rewrite ET.
    replace (- 64 * z - 216 * Lm - 9072 * a - 2710) with (2 + (- 16 * z - 54 * Lm - 2268 * a - 678) * 4) by ring.
    rewrite Z_mod_plus_full. discriminate. }
  split; [exact EM|]. split; [exact ET|]. unfold tailF. cbv zeta. rewrite EM. cbn [tq tM tT tG tS].
  rewrite EF, EC. assert (EQ : Z.of_N (lin3e0_fastphi.LpF (p - 1)) = Lm) by apply LpF_Z.
  repeat split; lia.
Qed.
Lemma qKz_p : qKz (p - 1 - 1) = 2 * Lm - 92 * a - 30.
Proof.
  destruct lvE_pa as [Pa _]. destruct lvE_L as (_ & _ & _ & F4 & _). unfold qKz.
  replace (S (S (p - 1 - 1))) with p by lia. rewrite F4.
  replace (2 * (3 * Lm + 1) - 32 - 6 * Z.of_nat (p - 1 - 1)) with ((2 * Lm - 92 * a - 30) * 3) by lia.
  apply Z.div_mul. lia.
Qed.
Lemma mul_le_1000 x y : 0 <= x -> y <= 1000 * x -> x * y <= 1000 * (x * x).
Proof. intros. nia. Qed.
Lemma EvE_bd : Lm <= EV /\ EV <= 30736 * 16 ^ Z.of_nat p.
Proof.
  destruct tailE as (_ & _ & Eq & EMt & ETt & _). destruct lvE_L as (_ & _ & _ & F4 & HL1). pose proof lvE_p3 as Hp.
  destruct z_bd as [Z0 Z1]. destruct lvE_pa as [Pa A21]. pose proof lvE_La as La.
  unfold EvEF. cbv zeta. rewrite Eq, EMt, ETt. unfold lin3e22_aend.EvEo.
  replace (Z.of_nat (S M2 + (p - 1) - 2)) with (2 * Z.of_nat (p - 1) + 2) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (4 ^ 2) with 16.
  replace (Z.of_nat p) with (Z.succ (Z.of_nat (p - 1))) in F4 |- * by lia. rewrite !Z.pow_succ_r in F4 |- * by lia.
  rewrite pow4_sq. set (P4 := 4 ^ Z.of_nat (p - 1)) in *.
  pose proof (mul_le_1000 P4 (- 256 * z - 870 * Lm - 36288 * a - 10842) ltac:(lia) ltac:(lia)) as HM.
  assert (HU0 : 0 <= P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) by (apply Z.mul_nonneg_nonneg; lia).
  replace (480 * P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) with (480 * (P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842))) by ring.
  set (U := P4 * (- 256 * z - 870 * Lm - 36288 * a - 10842)) in *. assert (HQ : P4 <= P4 * P4) by (clear;nia).
  set (QQ := P4 * P4) in *. clearbody U QQ. split.
  - apply Z.div_le_lower_bound; lia.
  - apply Z.div_le_upper_bound; lia.
Qed.
Theorem aE_val :
  aE p c k gA gB = EV + 64 * z + 416 * Lm + 9072 * a + 2784 /\
  lifeF M2 p G2 = EV + 276 * a + 88 /\ Z.of_nat (lin3m3_ovf.cOvN (M2 + p + 3)) = 4 /\ Z.of_nat (debc (2 * p + 4)) = 4.
Proof.
  destruct tailE as (_ & _ & Eq & EMt & ETt & EGt & ESt). destruct lvE_pa as [Pa A21]. pose proof qKz_p as EK.
  destruct (statsE m0 p Hm (lev_p m0 l Hm1 HN HL)) as (_ & _ & _ & _ & _ & _ & _ & _ & A9 & _ & A11 & A12 & _).
  split; [|split; [|split]].
  - unfold aE, aF. cbv zeta. rewrite Eq, ESt, EGt, EK. lia.
  - unfold lifeF. replace (M2 + p + 3)%nat with (S (2 * p + 4)) by lia. rewrite cells0_k, A9. lia.
  - replace (M2 + p + 3)%nat with (S (2 * p + 4)) by lia. rewrite cOv_k. replace (S (2 * p + 4)) with (2 * p + 5)%nat by lia. rewrite A11, A9. lia.
  - rewrite A12. reflexivity.
Qed.
End Real.
End lin3e72_num.

Module lin3e72_climb.
Import lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3m3_reent
 lin3e55_off lin3e69_stop lin3e55_chk lin3e70_chk lin3d32_climb lin3e72_lev lin3e72_num lin3e72_word.
Local Open Scope Z_scope.
Lemma win_size m l : (1 <= m)%nat -> NumL l -> LockedL m l ->
  (4 * N.of_nat (2 * lp l + 5) + 7 <= 4 ^ N.of_nat (m + 5))%N /\ (3 * m + 20 <= lp l)%nat.
Proof.
  intros Hm HN HL. pose proof (lev_pa m l Hm HN HL). pose proof (lev_am m l Hm HN HL).
  pose proof (lev_a4 m l Hm HN HL) as A4. split; [|lia].
  apply N2Z.inj_le. rewrite p4_NZ. replace (Z.of_nat (m + 5)) with (Z.of_nat (S m) + 4) by lia.
  rewrite Z.pow_add_r, <- A4 by lia. change (4 ^ 4) with 256. lia.
Qed.
Lemma p16_4 n : 16 ^ Z.of_nat n = 4 ^ Z.of_nat (2 * n).
Proof. replace (Z.of_nat (2 * n)) with (2 * Z.of_nat n) by lia. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma toN_mod4 T q : 0 <= T -> T = 4 * q -> (Z.to_N T mod 4 =? 0)%N = true.
Proof.
  intros H0 E. apply N.eqb_eq. apply N2Z.inj. rewrite N2Z.inj_mod, Z2N.id by lia. rewrite E, Z.mul_comm. apply Z_mod_mult.
Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation E := (16 ^ Z.of_nat (kOf l)).
Local Notation M2 := (S (S (lp l))).
Local Notation G2 := (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Lemma ev_rt : exists r t, m0 = (2 * r)%nat /\ (1 <= r)%nat /\ k = (t + r + 1)%nat /\ (3 <= t)%nat /\ (2 * k + m0 + 4 = p)%nat /\
  3 * a + 1 = 4 * 16 ^ Z.of_nat r.
Proof.
  pose proof He as He'. apply Nat.even_spec in He'. destruct He' as [r Er]. destruct (kOf_par m0 l ltac:(lia) HN HL) as [_ Kp].
  specialize (Kp He).
  pose proof (lev_am m0 l ltac:(lia) HN HL) as Am. destruct (lvE_pa m0 l Hm He HN HL) as [Pa _].
  exists r, (k - r - 1)%nat. repeat split; try lia.
  pose proof (lev_a4 m0 l ltac:(lia) HN HL) as A4. rewrite A4, Er.
  replace (Z.of_nat (S (2 * r))) with (Z.succ (2 * Z.of_nat r)) by lia. rewrite Z.pow_succ_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Theorem climbE : exists x, climbChk (S p) (eE p c k gA gB + lin3d39_inst.c1N (S p)) [Z.of_N (6 * lin3e0_fastphi.LpF p)] (0%nat, []) = Some x.
Proof.
  destruct ev_rt as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (cstE m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1 & _).
  destruct (eE_val m0 l Hm He HN HL) as [EE _]. destruct (z15 m0 l Hm He HN HL) as (Z15 & _).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa _]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & _ & _ & F4 & HL1).
  destruct (gdb_ok _ (cw_gdb m0 t r)) as (N1 & O1 & _).
  eexists. apply (climb_one (S p) (cw m0 t r)); try assumption.
  - rewrite cw_len. lia.
  - pose proof (cw_Tv m0 t r) as HT. replace (m0 + 2 * t + 2 * r + 6)%nat with p in HT by lia.
    apply (f_equal Z.of_N) in HT. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_NZ, !p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EE2 : E = 16 * (16 ^ Z.of_nat t * 16 ^ Z.of_nat r)).
    { rewrite Ek. replace (Z.of_nat (t + r + 1)) with (Z.succ (Z.of_nat t + Z.of_nat r)) by lia.
      rewrite Z.pow_succ_r, Z.pow_add_r by lia. reflexivity. }
    rewrite EE, C1. rewrite F4 in HT. rewrite EE2 in Z15.
    set (YX := 16 ^ Z.of_nat t * 16 ^ Z.of_nat r) in *. set (X := 16 ^ Z.of_nat r) in *. set (TT := Z.of_N (Tv (cw m0 t r))) in *.
    set (zz := z) in *. clearbody YX X TT zz. lia.
  - rewrite N2Z.inj_mul, LpF_Z, L0. cbn [Z.of_N]. lia.
Qed.
Theorem reentE : reentChk (S p) (GsF p c k gA gB) (6 * lin3e0_fastphi.LpF p) (hME p c k gA gB) =
  Some (eE p c k gA gB, st2E p c k gA gB).
Proof.
  destruct climbE as [x Hx].
  destruct (cstE m0 l Hm He HN HL) as (U0 & U1 & U2 & U3 & B1 & C0 & C3 & T3 & T0 & W0 & W3 & KT & KD & C1 & MR).
  destruct (eE_val m0 l Hm He HN HL) as [EE EG]. destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21].
  destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1). destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1].
  pose proof (lvE_La m0 l Hm He HN HL) as La. destruct (numE m0 l Hm He HN HL) as (_ & _ & _ & M4 & _ & M6 & _).
  assert (E1 : cstepN (S p) (eE p c k gA gB) (6 * lin3e0_fastphi.LpF p) = 4 * z + 24 * Lm + 414 * a + 124).
  { unfold cstepN. rewrite EE, B1, N2Z.inj_mul, LpF_Z, L0. cbn [Z.of_N]. lia. }
  unfold reentChk. cbv zeta. fold (eE p c k gA gB). rewrite Hx. fold (st2E p c k gA gB).
  rewrite E1, M6, T3, U3.
  replace (4 * z + 24 * Lm + 414 * a + 124 <=? - (3 * Z.of_nat p + 8)) with true by (symmetry; apply Z.leb_le; lia).
  replace (Z.even (4 * z + 24 * Lm + 414 * a + 124)) with true.
  2: { symmetry. replace (4 * z + 24 * Lm + 414 * a + 124) with (2 * (2 * z + 12 * Lm + 207 * a + 62)) by ring. rewrite Z.even_mul. reflexivity. }
  replace (0 <=? 64 * z + 24 * Lm + 8934 * a + 2602 + (384 * Lm + 120)) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.
Theorem offAllE g : (4100 <= g)%N -> arrivesF M2 p G2 g.
Proof.
  intro Hg. apply (after_marker M2 p (m0 + 5) G2 g (proj1 (tailE m0 l Hm He HN HL))).
  destruct ev_rt as (r & t & Em & Hr & Ek & Ht & Kp & A4).
  destruct (frE m0 l Hm He HN HL) as [EF EC]. destruct (numE m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & EG & _).
  destruct (lvE_pa m0 l Hm He HN HL) as [Pa A21]. destruct (lvE_L m0 l Hm He HN HL) as (L0 & L1 & L2 & F4 & HL1).
  destruct (z_bd m0 l Hm He HN HL) as [Z0 Z1]. pose proof (lvE_La m0 l Hm He HN HL) as La.
  destruct (z15 m0 l Hm He HN HL) as (Z15 & _). destruct (win_size m0 l ltac:(lia) HN HL) as [WS WP].
  assert (ED : Ev (frW M2) - Z.of_N G2 = - 64 * z - 216 * Lm - 9072 * a - 2712) by lia.
  destruct (txV_ok r) as (GV & LV & EW). destruct (gdb_ok _ GV) as (NV & _ & OB).
  assert (HC : (Z.to_N (Ev (frW M2) - Z.of_N G2) mod 4 ^ N.of_nat (S (2 * r + 6)))%N = Tv (txW r)).
  { apply cong_mod; [lia | apply txW_len |].
    pose proof (txW_Tv r) as HT. apply (f_equal Z.of_N) in HT. rewrite N2Z.inj_add, !N2Z.inj_mul, p16_NZ in HT. cbn [Z.of_N] in HT.
    assert (EP : 4 ^ Z.of_nat (S (2 * r + 6)) = 16384 * 16 ^ Z.of_nat r).
    { replace (Z.of_nat (S (2 * r + 6))) with (2 * Z.of_nat r + 7) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by (clear;lia). change (4 ^ 2) with 16. change (4 ^ 7) with 16384. ring. }
    replace (15 * (Ev (frW M2) - Z.of_N G2 - Z.of_N (Tv (txW r)))) with (89088 * E + 840 * 4 ^ Z.of_nat p + (-12) * 4 ^ Z.of_nat (S (2 * r + 6))).
    2: { rewrite EP, F4, ED. set (X := 16 ^ Z.of_nat r) in *. set (TV := Z.of_N (Tv (txW r))) in *. set (EE := E) in *. set (zz := z) in *.
         clearbody X TV EE zz. lia. }
    apply Z.divide_add_r; [apply Z.divide_add_r|]; apply Z.divide_mul_r.
    - rewrite p16_4. apply p4_dvd. clear - Em Kp WP;lia.
    - apply p4_dvd. clear - Em WP;lia.
    - apply Z.divide_refl. }
  rewrite EW in HC.
  destruct (win_mod _ _ _ _ _ HC ltac:(lia) NV ltac:(discriminate)) as [WL WD]. rewrite LV in WL, WD.
  replace (S (2 * r + 4)) with (m0 + 5)%nat in WL,WD by (clear - Em;lia).
  unfold markerB. cbv zeta. unfold lin3r14_win.winOK. rewrite WD, WL, OB.
  assert (H0 : 0 <= Ev (frW M2) - Z.of_N G2) by (clear - A21 EF EG Z1;lia).
  rewrite !andb_true_iff, !Nat.leb_le, !N.leb_le, Z.leb_le, N.ltb_lt.
  repeat split; try assumption; try (clear - WP WS;lia).
  - replace (S (p-1)) with p by (clear - WP;lia).
    apply N2Z.inj_le. rewrite !N2Z.inj_mul, p4_NZ, F4, Z2N.id by assumption. cbn [Z.of_N]. clear - ED Z1 A21 HL1; lia.
  - apply (toN_mod4 _ (-16*z - 54*Lm - 2268*a - 678)); [exact H0|clear - ED;lia].
  - apply N2Z.inj_lt. rewrite N2Z.inj_add, Z2N.id, p4_NZ by assumption.
    replace (Z.of_nat (S M2)) with (Z.of_nat p + 3) by lia.
    rewrite Z.pow_add_r, F4 by (clear;lia). change (4 ^ 3) with 64. cbn [Z.of_N]. clear - ED Pa Z0 A21 La;lia.
  - clear - EG La Pa Z0;lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e72_climb.
