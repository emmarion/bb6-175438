From L3 Require Import d27_to_d36_late e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e63_to_e72_lev e72_climb_to_climb e72_to_e76_num
 e74_to_e76_ev.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3s7_blk lin3e35_kap lin3e55_off.
Import lin3b1_jump lin3s7_blk lin3e22_chk lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e36_ar.
Import lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e74_cyc lin3e72_word lin3e72_climb lin3e69_stop lin3e76_num lin3e36_ar lin3e36_res
 lin3e36_resK lin3e29_chain.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Ai5 j : 5 * Z.of_N (Ai j) + 1 = 16 ^ Z.of_nat j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [Ai]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation EV := (fun i : nat => EvEK (lp l) (xqN (m0 + 2) i)).
Lemma P0K_real : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. unfold P0K, lK. replace (m0 + 2 - 1)%nat with (S m0) by lia.
  rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL in Pa. lia.
Qed.
Lemma lK_real : Z.of_N (lK (m0 + 2)) = 4 * a + 1.
Proof. unfold lK. replace (m0 + 2 - 1)%nat with (S m0) by lia. rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL. lia. Qed.
Lemma WK_real : Z.of_N (WK (m0 + 2)) = 16 * P4.
Proof.
  unfold PbK. rewrite P0K_real, N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2.
  replace (Z.of_nat (S (2 * p + 3))) with (4 + 2 * Z.of_nat p) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Theorem GK_val j : 5 * Z.of_N (GK (m0 + 2) j) =
  160 * (P4 * ((1440 * a + 828) * 16 ^ Z.of_nat j)) + (1440 * a + 828) * 16 ^ Z.of_nat j - 160 * P4 - 2020 * a - 668.
Proof.
  rewrite (GKZ (m0 + 2) ltac:(lia) j). unfold Gz, cz. rewrite lK_real, WK_real, p16_NZ, <- (Ai5 j). ring.
Qed.
Lemma gap_num i : (i < k)%nat ->
  EV i - 24 * L - 12 * zAi i - 1976 * a - 588 - EV (S i) - 6 * Z.of_nat p - 20 = 4 + Z.of_N (GK (m0 + 2) (S i)).
Proof.
  intro Hi. destruct (EV_bd m0 l Hm HN HL i Hi) as [_ ED]. destruct (z_closed m0 l Hm HN HL i) as [ZA _].
  pose proof (GK_val (S i)) as EG. pose proof (P4_L m0 l Hm HN HL) as PL. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  cbv beta in *. rewrite Nat2Z.inj_succ, Z.pow_succ_r in EG by lia.
  set (X := 16 ^ Z.of_nat i) in *. set (pp := P4) in *. set (ll := L) in *. set (aa := a) in *.
  replace (32 * pp * ((13248 + 23040 * aa) * X)) with (423936 * (pp * X) + 737280 * (pp * (aa * X))) in ED by ring.
  replace (160 * (pp * ((1440 * aa + 828) * (16 * X)))) with (2119680 * (pp * X) + 3686400 * (pp * (aa * X))) in EG by ring.
  replace ((1440 * aa + 828) * (16 * X)) with (23040 * (aa * X) + 13248 * X) in EG by ring.
  replace (- (3312 + 5760 * aa) * X) with (- 3312 * X - 5760 * (aa * X)) in ZA by ring.
  set (px := pp * X) in *. set (pax := pp * (aa * X)) in *. set (ax := aa * X) in *.
  set (e0 := EvEK p (xqN (m0 + 2) i)) in *. set (e1 := EvEK p (xqN (m0 + 2) (S i))) in *. set (zi := zAi i) in *.
  set (g := Z.of_N (GK (m0 + 2) (S i))) in *. clearbody X pp ll aa px pax ax e0 e1 zi g. lia.
Qed.
Theorem gap_law Fb0 i : (i < k)%nat ->
  gapZ p c K kap gA gB Fb0 (S i) = 4 + Z.of_N (GK (m0 + 2) (S i)).
Proof.
  intro Hi. pose proof (gap_num i Hi) as GN. destruct (good_S m0 l Hm HN HL i Hi) as [G1 G2]. cbv beta in *.
  pose proof (FbZ_val m0 l Hm HN HL i Hi) as EF. cbv beta in EF.
  unfold gapZ. cbn [FbQ Nat.add]. rewrite (gK_val m0 l Hm HN HL).
  set (fz := FbZ p c K kap gA gB i) in *. set (e0 := EvEK p (xqN (m0 + 2) i)) in *. set (e1 := EvEK p (xqN (m0 + 2) (S i))) in *.
  set (g := Z.of_N (GK (m0 + 2) (S i))) in *. clearbody fz e0 e1 g. lia.
Qed.
Corollary gap_nat Fb0 i : (i < k)%nat ->
  Z.to_nat (gapZ p c K kap gA gB Fb0 (S i)) = (4 + N.to_nat (GK (m0 + 2) (S i)))%nat.
Proof. intro Hi. rewrite (gap_law Fb0 i Hi). lia. Qed.
Theorem fits_odd : Nat.odd m0 = true ->
  fitsK (m0 + 2) (k - i0K (m0 + 2) - 1) /\ (4 <= i0K (m0 + 2) + 1)%nat /\ (i0K (m0 + 2) + (k - i0K (m0 + 2) - 1) + 1 = k)%nat.
Proof.
  intro Ho. destruct (kOf_par m0 l Hm HN HL) as [Po _]. specialize (Po Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  apply Nat.odd_spec in Ho. destruct Ho as [r Er].
  assert (EI : i0K (m0 + 2) = (r + 3)%nat).
  { replace (m0 + 2)%nat with (kaP true r) by (unfold kaP; lia). apply (i0_P true r). }
  rewrite EI. unfold fitsK. rewrite EI. unfold PbK. rewrite P0K_real. repeat split; lia.
Qed.
End Real.
Section RealE.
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
Local Notation M2 := (S (S (lp l))).
Local Notation u := (4 ^ Z.of_nat (lp l - 1)).
Local Notation Fk := (16 ^ Z.of_nat (kOf l - 1)).
Local Notation G1 := (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Theorem EV1_k : EV1 = EvEK p (xqN (m0 + 2) k).
Proof.
  pose proof (EV15 m0 l ltac:(lia) HN HL k) as E0. pose proof (xz15 m0 l ltac:(lia) HN HL k) as X. cbv beta in E0.
  pose proof (EV1_15 m0 l Hm He HN HL) as E1.
  destruct (atoms m0 l Hm He HN HL) as (A1 & A2 & _ & A4 & _). destruct (bnds m0 l Hm He HN HL) as (_ & _ & _ & _ & _ & _ & B7 & _).
  rewrite A4 in X. rewrite A1, A2 in E0.
  set (xk := xZ p c (KfL p) gA gB k) in *.
  assert (HX : 15 * (u * xk) = 211968 * (u * Fk) + 368640 * (u * (a * Fk)) + 960 * (u * a) + 312 * u).
  { replace (15 * (u * xk)) with (u * (15 * xk)) by ring. rewrite X. ring. }
  replace (4 * u * xk) with (4 * (u * xk)) in E0 by ring.
  set (ux := u * xk) in *. set (uu := u * u) in *. set (uf := u * Fk) in *. set (ua := u * a) in *. set (uaf := u * (a * Fk)) in *.
  set (u1 := u) in *. set (ev := EvEK p (xqN (m0 + 2) k)) in *. set (e1 := EV1) in *. clearbody ux uu uf ua uaf u1 ev e1. lia.
Qed.
Theorem g1_law Fb : FbReal m0 l Fb -> gF M2 (p - 1) G1 Fb = 4 + Z.of_N (GK (m0 + 2) k).
Proof.
  intro HF. unfold FbReal in HF. rewrite (g1_val m0 l Hm He HN HL Fb), EV1_k, HF.
  pose proof (kOf_ge2 m0 l ltac:(lia) HN HL) as K2.
  pose proof (gap_num m0 l ltac:(lia) HN HL (Nat.pred k) ltac:(lia)) as GN. cbv beta in GN.
  replace (S (Nat.pred k)) with k in GN by lia. exact GN.
Qed.
Theorem fits_even :
  fitsK (m0 + 2) (k - i0K (m0 + 2)) /\ (4 <= i0K (m0 + 2))%nat /\ (i0K (m0 + 2) + (k - i0K (m0 + 2)) = k)%nat /\
  (4 * (i0K (m0 + 2) + (k - i0K (m0 + 2))) + 2 * (m0 + 2) + 8 = PbK (m0 + 2))%nat.
Proof.
  destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & _).
  assert (EI : i0K (m0 + 2) = (r + 3)%nat).
  { replace (m0 + 2)%nat with (kaP false (r - 1)) by (unfold kaP; lia). rewrite (i0_P false (r - 1)). lia. }
  rewrite EI. unfold fitsK. rewrite EI. unfold PbK. rewrite (P0K_real m0 l ltac:(lia) HN HL). repeat split; lia.
Qed.
End RealE.
#[local] Unset Default Proof Using.
