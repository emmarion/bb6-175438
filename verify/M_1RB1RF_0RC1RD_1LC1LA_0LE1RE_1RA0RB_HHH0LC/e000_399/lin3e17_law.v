From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3e12_place.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump lin3c3_marker lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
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
Lemma Abs_gap P w G hs Zf Gf : Abs P w G hs Zf Gf -> Gf = absG G hs.
Proof. induction 1; [reflexivity|assumption]. Qed.
Lemma absG_dts p : (1 <= p)%nat -> forall G, absG G (dtsN p) = 2.
Proof.
  induction p as [|p IH]; [lia|]. intros _ G. cbn [dtsN absG]. destruct p as [|p]; [reflexivity|].
  apply IH. lia.
Qed.
Definition objT (p : nat) (rr : side) : side :=
  tc t1 *> [S0]^^(N.to_nat (6 * LpN p - 4)) *> trainR (lin3e12_place.dtr p) (mk6 *> [S0]^^6 *> rr).
Theorem e17_merge_abs q w Zf Gf hb l n rr : (2 <= q)%nat -> okG w -> length w = q -> 1 <= idx w ->
  absF q (Ev w) w (6 * LpN (q - 1) - 4) (dtsN (q - 1)) = Some (Zf, Gf) ->
  okG Zf /\ length Zf = (2 * q - 1)%nat /\ 1 <= idx Zf /\
  Ev Zf = (4 ^ Z.of_nat (q - 1) * Ev w - cK (q - 1))%Z /\
  exists n', N.of_nat n' + cellsW Zf = N.of_nat n + cellsW w + qK (q - 1) /\
    (3 * Z.of_N (idx Zf) + Z.of_nat n' =
     (4 ^ Z.of_nat (q - 1) - 1) * Ev w + (3 * Z.of_N (idx w) + Z.of_nat n)
     + (Z.of_N (qK (q - 1)) - cK (q - 1) + 2 * Z.of_nat q - 2))%Z /\
    cfgR l n (reg hb w) (objT (q - 1) rr) -[tm]->* cfgR l n' (reg hb Zf) (tc t1 *> [S0]^^2 *> rr).
Proof.
  intros Hq Hw Lw H1 EA.
  pose proof (absF_ok _ _ _ _ _ _ Hq EA) as HA.
  destruct (abs_run q w _ _ Zf Gf HA hb l n rr Hw Lw Hq H1) as (K & L & I & E & n' & Q & R).
  rewrite dtsN_length in L. rewrite absT_dts in E. rewrite absQ_dts in Q.
  pose proof (Abs_gap _ _ _ _ _ _ HA) as EG. rewrite (absG_dts (q - 1) ltac:(lia)) in EG. subst Gf.
  split; [exact K|]. split; [lia|]. split; [exact I|]. split; [exact E|].
  exists n'. split; [exact Q|]. split.
  - pose proof (idx3 w (okG_fex w Hw)) as I3. pose proof (idx3 Zf (okG_fex Zf K)) as I3f. rewrite Lw in I3.
    rewrite L in I3f. rewrite E in I3f. nia.
  - unfold objT. rewrite (dts_train (q - 1) rr ltac:(lia)). exact R.
Qed.
