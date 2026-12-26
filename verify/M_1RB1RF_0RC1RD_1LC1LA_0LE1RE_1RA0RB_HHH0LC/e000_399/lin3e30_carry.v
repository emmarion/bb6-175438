From BusyCoq Require BB62 Helper.
From L3 Require lin3d25_window lin3e0_fastphi lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_ret lin3e12_place lin3e12_ret lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition AscR (P : nat) (s n G : N) (z : list lev) (X1 : N) (z' : list lev) : Prop :=
  forall Rt Bs0, exists Gs Rr1 Bs s1 n1 Ge BsN a Rr,
    runsZ P z Rt = trailRuns Gs Rr1 /\ Crosses P s n G Gs Bs s1 n1 Ge /\
    End (Bs ++ Bs0) P s1 n1 Ge (den Rr1 0inf) (BsN ++ Bs0) a Rr /\
    gapsR BsN ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) = [S0]^^(N.to_nat (X1 - 2)) *> denZ P z' Rt.
Definition AscV (P : nat) (X r : Z) (z : list lev) (X1 : N) (z' : list lev) : Prop :=
  forall s n G, (s <= 2 * LpN (S P))%N -> Z.of_N (6 + 3 * s + n) = X -> Z.of_N G = (r + Z.of_N (bOf (S P) s))%Z ->
  AscR P s n G z X1 z'.
Theorem ascV_nil P X r : 1 <= P -> (0 <= r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))%Z -> (0 <= r)%Z ->
  AscV P X r [] (Z.to_N X)
       [([(6 * lin3e0_fastphi.LpF P)%N], Some (Z.to_N (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))), None)].
Proof.
  intros HP Hg Hr s n G Hs EX EG Rt Bs0.
  set (g := Z.to_N (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))).
  assert (EPl : placeB P s G = Some g).
  { unfold placeB.
    assert (E1 : ((s <=? 2 * LpN (S P)) && (bOf (S P) s <=? G))%N = true).
    { apply andb_true_intro. split; apply N.leb_le; [exact Hs|]. clear - EG Hr. lia. }
    rewrite E1. cbv zeta.
    assert (E2 : (Z.of_N (G - bOf (S P) s) - lin3d25_window.UoN P - lin3s6_kd.KdC P =
                  r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))%Z).
    { revert EG Hr. generalize (bOf (S P) s), (lin3d25_window.UoN P), (lin3s6_kd.KdC P). clear. intros. lia. }
    rewrite E2. destruct (Z.leb_spec 0 (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))) as [_|Hn]; [reflexivity|].
    exfalso. revert Hg Hn. generalize (r - (lin3d25_window.UoN P + lin3s6_kd.KdC P))%Z. clear. intros. lia. }
  exists (@nil N). exists Rt. exists (@nil N). exists s. exists n. exists G. exists ((6 + 3 * s + n)%N :: nil).
  exists (N.of_nat (6 * Lp P + 2)). exists (trRuns (dtr P) (endRuns g Rt)).
  split; [reflexivity|]. split; [apply crosses_nil; exact Hs|]. split; [apply End_place; assumption|].
  rewrite <- EX, N2Z.id.
  rewrite gapsR_one, denZ_cons, trailR_one.
  change (runsA P (Some g) (runsB P None (runsZ (Pnx P) [] Rt))) with (trRuns (dtr P) (endRuns g Rt)).
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
  replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (6 * N.of_nat (Lp P))) by lia. reflexivity.
Qed.
