From BusyCoq Require BB62 Helper.
From L3 Require lin3m2_ahalf lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3b2_rle lin3b1_jump lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e26_step.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv lin3e33_trunc lin3e94_trunc lin3e94_end lin3e9_inv lin3c3_marker lin3e109_cst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section G.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0 := (P0K ka).
Notation rho := (rk P0 (dK ka) (G0K ka) nn).
Notation i := (i0K ka + (nn - 2))%nat.
Definition rrOf (n : nat) (Gx : N) (objs : list obj) (R : list run) : side :=
  trailR (map (fun r => (fB P0 r - 2)%N) (map (lin3e92_inv.remT ka i) (seq 3 (n - 1))))
         ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den (runsT (PK ka) objs R) 0inf).
Theorem trs_shape n Gx objs R l cf : (4 <= nn)%nat -> (1 <= n)%nat ->
  0 <= gOf ka nn -> 2 <= hOf ka nn ->
  TrS ka nn n Gx objs R l cf ->
  exists Ktop r0, cf = lin3w_wipe.CHr l Ktop [Tp] r0 /\ Forall (le 2) Ktop /\
    rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0) + Z.to_nat (gOf ka nn))) *>
      mk6 *> [S0]^^(Z.to_nat (hOf ka nn)) *> rrOf n Gx objs R.
Proof.
  intros Hn Hn1 Hg Hh HI.
  destruct (trs_chr ka nn Hk Hfit n Gx objs R l cf Hn HI) as (Ktop & r0 & E & HK & HZ). cbv zeta in HZ.
  exists Ktop, r0. split; [exact E|]. split; [exact HK|]. rewrite HZ.
  rewrite (room_gOf ka nn Hk Hfit Hg), Nat2Z.id.
  unfold lin3e92_inv.rzC. replace n with (S (n - 1)) at 1 by lia. cbn [seq map trailR].
  assert (He : lin3e92_inv.expOK i 2).
  { unfold lin3e92_inv.expOK. destruct Hfit as [F1 F2]. unfold i0K. lia. }
  pose proof (fB_remT ka Hk i 2 (le_n _) He ltac:(unfold hOf in Hh; lia)) as EF.
  replace (N.to_nat (fB P0 (lin3e92_inv.remT ka i 2) - 2)) with (Z.to_nat (hOf ka nn)) by (unfold hOf; lia).
  unfold rrOf. reflexivity.
Qed.
End G.
