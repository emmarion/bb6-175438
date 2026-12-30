(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c3_to_d16_seeds d27_to_d36_late e22_to_e57_ev e25_to_e67_next e63_to_e72_lev.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_cyc.
Import lin3d16_seeds lin3e22_fam lin3e22_chk lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_const lin3e65_lock lin3e67_step lin3e67_lock
 lin3e69_lci lin3e69_seq lin3e69_stop lin3e69_size lin3e22_stop lin3e72_lev.
(* Visit 0 is the initial crossing. Visit S i is cycle i. The visit number
   indexes the same geometric sequence before and after the first return. *)
Definition visitX (m j : nat) := xs (x0Kap (m + 2)) (DKap (m + 2)) j.
Definition visitV m l j := EvEK (lp l) (visitX m j).
Definition visitFb m l j :=
  visitV m l j - 24 * LN_ (lp l) + 3 * Z.of_N (visitX m j) - 320 * aL m - 108.
Lemma k1_488 : k1 488 = 488.
Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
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
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation xq := (xqN (m0 + 2)).
Local Notation xz := (xZ (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l)).
Local Notation EV := (fun i : nat => EvEK (lp l) (xqN (m0 + 2) i)).
Lemma kap4 : Z.of_N (p4 (m0 + 2)) = 12 * a + 4.
Proof.
  rewrite lin3e29_chain.p4_Z. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  replace (Z.of_nat (m0 + 2)) with (Z.succ (Z.of_nat (S m0))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma xs15 j : 15 * Z.of_N (xs (x0Kap (m0 + 2)) (DKap (m0 + 2)) j) = (828 + 1440 * a) * 16 ^ Z.of_nat j + 960 * a + 312.
Proof.
  pose proof (xs_closed (m0 + 2) j) as E. pose proof kap4 as K4.
  assert (EW : Z.of_N (16 ^ N.of_nat j) = 16 ^ Z.of_nat j) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (ED : Z.of_N (DKap (m0 + 2)) = 960 * a + 312) by (unfold DKap; lia).
  assert (EC : Z.of_N (cKap (m0 + 2)) = 828 + 1440 * a) by (unfold cKap; lia).
  apply (f_equal Z.of_N) in E. rewrite N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, EW, ED, EC in E.
  change (Z.of_N 15) with 15 in E. rewrite E. ring.
Qed.
Lemma xq15 i : 15 * Z.of_N (xq i) = (13248 + 23040 * a) * 16 ^ Z.of_nat i + 960 * a + 312.
Proof. unfold xqN. rewrite (xs15 (S i)), Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
Lemma ccZ_val : ccZ p c K = - 552 * a - 160.
Proof.
  destruct (EvF_lv m0 l Hm HN HL) as [EE _]. destruct (levC m0 l Hm HN HL) as (EUA & _ & ECA & _ & _ & _ & _ & EWA & _).
  pose proof (lev_L4 m0 l Hm HN HL) as L4. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold ccZ, gdZ. rewrite EE, EUA, ECA, EWA, <- L4. lia.
Qed.
Lemma xz15 i : 15 * xz i = (13248 + 23040 * a) * 16 ^ Z.of_nat i + 960 * a + 312.
Proof.
  rewrite xZ_eq, ccZ_val. destruct (z_closed m0 l Hm HN HL i) as [A1 _].
  lia.
Qed.
Theorem orbit i : xz i = Z.of_N (xq i).
Proof. pose proof (xz15 i). pose proof (xq15 i). lia. Qed.
Lemma visit_last : Z.of_N (visitX m0 (S k)) = - 552 * a - 160 - 4 * zA p c gA gB k.
Proof. change (visitX m0 (S k)) with (xq k). rewrite <- orbit, xZ_eq, ccZ_val. reflexivity. Qed.
Lemma k_le : (2 * k + m0 + 3 <= p)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. rewrite (kOf_val m0 l Hm HN HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. lia.
Qed.
Lemma P4_L : 4 * P4 = 3 * L + 1.
Proof. pose proof (lev_L4 m0 l Hm HN HL) as L4. rewrite Nat2Z.inj_succ, Z.pow_succ_r in L4 by lia. lia. Qed.
Lemma P4_big : 1000000 <= P4.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa.
  assert (4 ^ 10 <= P4) by (apply Z.pow_le_mono_r; lia). change (4 ^ 10) with 1048576 in *. lia.
Qed.
Lemma Q_P4 : Q = P4 * P4. Proof. apply pow4_sq. Qed.
Lemma Q_big : 1000000 * P4 <= Q.
Proof. rewrite Q_P4. pose proof P4_big. nia. Qed.
Lemma base_room : 1024 * (3 * a + 1) <= 3 * L + 1 /\ 5 <= a.
Proof.
  pose proof (lev_am m0 l Hm HN HL). pose proof (lev_pa m0 l Hm HN HL).
  split; [|lia]. rewrite (lev_a4 m0 l Hm HN HL), (lev_L4 m0 l Hm HN HL).
  change 1024 with (4 ^ 5). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia.
Qed.
Lemma visit_fit j d : (2 * j + m0 + 3 + d <= p)%nat ->
  4 ^ Z.of_nat d * ((1440 * a + 828) * 16 ^ Z.of_nat j) <= 32 * P4.
Proof.
  intro Fit. destruct base_room as [_ A].
  assert (H : 16 * (4 ^ Z.of_nat d * ((3 * a + 1) * 16 ^ Z.of_nat j)) <= P4).
  { rewrite (pw_i m0 l Hm HN HL j). change 16 with (4 ^ 2).
    rewrite <- !Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  eapply Z.le_trans with (4 ^ Z.of_nat d * (512 * ((3 * a + 1) * 16 ^ Z.of_nat j))).
  - apply Z.mul_le_mono_nonneg_l; [lia|]. rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r; lia.
  - lia.
Qed.
Lemma visit_price j : 15 * visitV m0 l j = 4096 * Q - 480 * (P4 * Z.of_N (visitX m0 j)) - 76.
Proof.
  unfold visitV. change (EvEK p (visitX m0 j)) with (EvEOf p (visitX m0 j)).
  rewrite EvEOf_15, N2Z.inj_add, N2Z.inj_mul, lin3e29_chain.p4_Z.
  change (Z.of_N 2) with 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite Q_P4. ring.
Qed.
Lemma visit_drop j : visitV m0 l j - visitV m0 l (S j) =
  32 * (P4 * ((1440 * a + 828) * 16 ^ Z.of_nat j)).
Proof.
  pose proof (xs15 j) as X. pose proof (xs15 (S j)) as Y.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in Y by lia.
  assert (D : Z.of_N (visitX m0 (S j)) = Z.of_N (visitX m0 j) + (1440 * a + 828) * 16 ^ Z.of_nat j)
    by (unfold visitX; lia).
  pose proof (visit_price j). pose proof (visit_price (S j)) as V. rewrite D in V. lia.
Qed.
Lemma visit_room j : (j <= k)%nat ->
  6 <= 6 * L - Z.of_N (visitX m0 j) - 138 * a - 46 /\
  Q <= visitV m0 l j + 8 * L - Z.of_N (visitX m0 j) + 8 /\ 4100 <= visitFb m0 l j.
Proof.
  intro Hj. pose proof k_le. pose proof (visit_fit j 0 ltac:(lia)) as F.
  change (4 ^ Z.of_nat 0) with 1 in F. destruct base_room. pose proof P4_L. pose proof P4_big.
  assert (U : Z.of_N (visitX m0 j) <= 3 * P4) by (unfold visitX; pose proof (xs15 j); lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) U) as M.
  pose proof (visit_price j). pose proof Q_P4. pose proof Q_big. unfold visitFb. lia.
Qed.
Lemma gbc : Z.of_N (gBv K) + Z.of_N (cOvv K) = 2 * Z.of_nat p + 8.
Proof.
  pose proof (lev_p m0 l Hm HN HL) as E.
  assert (K1 : k1 (2 * p + 4) = 2 * Z.of_nat p + 4).
  { destruct (Nat.eq_dec m0 1) as [->|Hne].
    - cbn [pk] in E. replace p with 242%nat by (cbn in E; lia). exact k1_488.
    - destruct (statsE m0 p ltac:(lia) E) as (_ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. }
  unfold KfL. cbn [gBv cOvv]. rewrite nat_N_Z.
  replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia. rewrite cells0_k, cOv_k.
  replace (S (2 * p + 3)) with (2 * p + 4)%nat by lia. rewrite K1. lia.
Qed.
Lemma gK_val x g : gK p K x g = Z.of_N g - EvEK p x - 6 * Z.of_nat p - 20.
Proof. pose proof gbc as G. unfold gK. lia. Qed.
Lemma aK_val x G : aK p K x G = EvEK p x + Z.of_N G + 2 * L + 3 * Z.of_nat p + 20.
Proof.
  destruct (EvF_lv m0 l Hm HN HL) as [_ Ecw]. destruct HN as (Hp & _). pose proof (qKv_k p Hp) as Eq.
  unfold aK. rewrite Ecw. lia.
Qed.
Definition Good (i : nat) (Fb : N) : Prop := (4100 <= Fb)%N /\ EV i + 6 * Z.of_nat p + 20 <= Z.of_N Fb.
Lemma GZ_val i : GZ p c gA gB i = 6 * L - Z.of_N (xq i) - 138 * a - 46.
Proof.
  destruct (EvF_lv m0 l Hm HN HL) as [E _]. pose proof (lev_L4 m0 l Hm HN HL).
  pose proof (orbit i) as X. unfold xZ in X. lia.
Qed.
Lemma n3_val i : (i < k)%nat -> n3Z p c K kap gA gB i = EV i + 8 * L - Z.of_N (xq i) + 8.
Proof.
  intro Hi. destruct (visit_room (S i) Hi) as [G _]. change (6 <= 6 * L - Z.of_N (xq i) - 138 * a - 46) in G.
  unfold n3Z. rewrite aK_val, GZ_val, Z2N.id by lia. pose proof (lev_pa m0 l Hm HN HL). cbv beta. lia.
Qed.
Lemma FbZ_val i : (i < k)%nat -> FbZ p c K kap gA gB i = visitFb m0 l (S i).
Proof.
  intro Hi. destruct (levC m0 l Hm HN HL) as (_ & _ & _ & ECB & _ & _ & EKd & _ & EWB).
  destruct (z_closed m0 l Hm HN HL i) as [_ B1]. pose proof (lev_pa m0 l Hm HN HL).
  pose proof (orbit i) as X. rewrite xZ_eq, ccZ_val in X.
  unfold FbZ, eBeZ, visitFb, visitV. rewrite (n3_val i Hi), B1, EKd, EWB, ECB.
  change (visitX m0 (S i)) with (xq i). cbv beta. lia.
Qed.
Section NA.
Hypothesis HNA : lNA l <= WB p.
Lemma bounds_at i Fb : (i < k)%nat -> Good i Fb -> cycle_bounds p c K kap gA gB (lNA l) i Fb.
Proof.
  intros Hi [HF GF]. unfold cycle_bounds.
  assert (EX : EvF K - (GZ p c gA gB i - 2) = Z.of_N (xq i + 2 * p4 (S p))).
  { pose proof (orbit i) as EO. unfold xZ in EO.
    rewrite N2Z.inj_add, N2Z.inj_mul, p4_Z. change (Z.of_N 2) with 2. lia. }
  destruct (levC m0 l Hm HN HL) as (_ & EUB & _ & ECB & _ & _ & EKd & _ & EWB).
  destruct (z_closed m0 l Hm HN HL 0) as [A0 B0]. change (16 ^ Z.of_nat 0) with 1 in A0.
  destruct (visit_room (S i) Hi) as (G & N & B). unfold visitV in N.
  change (visitX m0 (S i)) with (xq i) in G, N.
  pose proof (lev_pa m0 l Hm HN HL). destruct base_room.
  pose proof (FbZ_val i Hi) as F. unfold FbZ in F.
  rewrite GZ_val, (n3_val i Hi), gK_val, ECB. cbv beta in *.
  rewrite GZ_val in EX. repeat split; try assumption; lia.
Qed.
End NA.
End Real.
End lin3e74_cyc.
