(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb r2_to_r6_sym r_to_t_count.
From L3 Require one_marker.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3m3_beven.
Import lin3d16_comp lin3d25_comp lin3s2_train.
Definition mmemZ (P : nat) (e : Z) : Z := (pw2 P - lin3d25_comp.cA P - 3 * e - 1)%Z.
Lemma mmemZ_eq P e : Z.to_nat (mmemZ P e) = mmem P e.
Proof. unfold mmemZ, mmem. rewrite pw2_eq. reflexivity. Qed.
Definition Beven (P : nat) (G H' : N) (e' st : Z) : Prop :=
  let p1 := (P - 1)%nat in
  (3 <= P)%nat /\ e' = (Z.of_N G - Uout P - lin3d25_train.Kturn p1)%Z /\ (0 <= e' + Uout p1)%Z /\
  (e' <= - Tthr p1 - Z.of_nat p1 - 4)%Z /\ Z.even e' = true /\
  st = stepZ (Uout p1) (lin3d25_comp.cA p1) (pw2 p1) e' H' /\ (0 <= st + Uout p1)%Z /\ (lin3d27_death.Kd p1 <= st)%Z.
End lin3m3_beven.

Module lin3s4_sweep3.
Ltac st1 := eapply evstep_step; [first [eapply step_left; reflexivity | eapply step_right; reflexivity] | cbn].
End lin3s4_sweep3.

Module lin3e57_fun.
Import lin3r_round.
Local Open Scope Z_scope.
Local Close Scope Z_scope.
Lemma ls_two l (a b : nat) K T : ls l ((a :: b :: K) ++ T) = ls (ls l (K ++ T)) [a; b].
Proof. exact (lin3w_wipe.ls_append l [a; b] (K ++ T)). Qed.
Local Open Scope Z_scope.
End lin3e57_fun.

Module lin3d27_orbit.
Import lin3t_round lin3k_phi lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris.
Local Open Scope nat_scope.
Lemma HyB_const n : 1 <= n -> (0 <= z1k n - Kturn (pk n - 1) + Uout (pk n - 1))%Z.
Proof.
  intro Hn. pose proof (pk_ge n) as Hpk. set (p := pk n - 1).
  assert (Hp : 1 <= p) by (unfold p; lia).
  pose proof (UO_top p) as U.
  destruct (UO_step p t1 (2 * Lp p - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos p); lia)) as (c & E & Hc & _).
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in E by lia.
  assert (Hz : (4 <= z1k n)%Z).
  { destruct n as [|n']; [clear - Hn; lia|]. destruct (level_closed n') as (_ & _ & _ & _ & _ & _ & H1 & _).
    rewrite H1. pose proof (Lp_pos n'). lia. }
  unfold Kturn, Uout. destruct Hc as [-> | ->]; lia.
Qed.
End lin3d27_orbit.

Module lin3e65_tail.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d44_partial
 lin3m1_shed lin3d26_hand lin3d27_orbit.
Local Open Scope Z_scope.
Definition tokB3 (s n : N) : nat := 6 + (3 * N.to_nat s + N.to_nat n).
Definition tokB1 (m : nat) : nat := 3 + mS (2 * Lp (pk (S m)) - 2 - wk m) 2.
Definition gapB (m : nat) : Z := Uout (pk (S m) - 1) + z1k (S m) - Kturn (pk (S m) - 1).
Theorem tailB_run m s nn a H l0 r : (N.to_nat s <= 2 * Lp (pk (S m)))%nat ->
  Z.of_N a = UO (pk (S m)) t1 (N.to_nat s) + (10 - 58 * Z.of_nat (Lp m)) ->
  Z.of_N H = 2 ^ muZ (pk (S m)) + 1200 * Z.of_nat (Lp m) + 676 ->
  cfgR l0 (N.to_nat nn) (enc (phiO (pk (S m)) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat a) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->+
  cfgR (ls (ls l0 [2%nat; tokB3 s nn]) [2%nat; tokB1 m]) 2 (enc (phiO (pk (S m) - 1) (fresh (pk (S m) - 1))))
       (tc t1 *> [S0]^^(Z.to_nat (gapB m)) *> r).
Proof.
  intros Hs Ha HH.
  pose proof (pk_ge (S m)) as Hpk. pose proof (HyB_const (S m) ltac:(lia)) as Hy. destruct (level_closed m) as (_ & _ & Tp & _ & _ & _ & Zp & _). cbv zeta in Tp, Zp.
  pose proof (cA_closed m) as CA. pose proof (one_marker.Lp_wide (pk (S m)) ltac:(lia)) as Wd. pose proof (Lp_Z (pk (S m))) as LZ. pose proof (lin3d18_late.U_P (pk (S m)) ltac:(lia)) as UP.
  assert (exists b, Lp m = 4 * b + 1)%nat as [b Eb] by (destruct m as [|q]; [exists 0%nat|exists (Lp q)]; reflexivity).
  assert (EP : pk (S m) = (46 * Lp m + 13)%nat) by reflexivity. set (P := pk (S m)) in *. destruct P as [|p] eqn:EQ; [lia|]. replace (S p - 1)%nat with p in * by lia.
  destruct (one_marker.lost_size p (N.to_nat s) (N.to_nat nn) (10 - 58 * Z.of_nat (Lp m)) l0 (N.to_nat a) (N.to_nat H) (Z.to_nat (gapB m)) r) as (k & Ek & R).
  - lia.
  - lia.
  - exact Hs.
  - lia.
  - lia.
  - rewrite UP. unfold lin3d16_comp.Tthr in Tp. lia.
  - lia.
  - lia.
  - unfold gapB in *. fold P in Hy |- *. rewrite EQ in *. rewrite stepm_eq, CA, Zp, N_nat_Z, HH. replace (S p - 1)%nat with p in * by lia. lia.
  - replace (tokB1 m) with k; [exact R|]. rewrite lin3d32_climb.c1_formula in Ek by lia. unfold lin3d16_comp.Tthr, lin3d14_kappa.e in Tp. unfold tokB1, mS, wk. fold P. rewrite EQ. lia.
Qed.
Lemma gapB_val m : Uout (pk (S m) - 1) - Kturn (pk (S m) - 1) = -4 ->
  gapB m = 834 + 1382 * Z.of_nat (Lp m).
Proof.
  intro H.
  destruct (level_closed m) as (_ & _ & _ & _ & _ & _ & H1 & _). cbv zeta in H1.
  unfold gapB. rewrite H1. lia.
Qed.
End lin3e65_tail.
