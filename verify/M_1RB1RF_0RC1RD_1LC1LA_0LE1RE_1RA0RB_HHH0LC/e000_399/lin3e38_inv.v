From L3 Require lin3d25_window lin3e0_fastphi lin3e16_child lin3m2_ahalf lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e30_carry lin3e30_e2c lin3e34_tr lin3e34_link lin3e35_kap lin3e35_cst lin3e35_hcr lin3e36_deb lin3e38_up lin3e38_cyc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition L2C (ka h2 : nat) (c2 kap2 lo2 M2 : Z) (ent : bool) (k02 : nat) (D02 : Z) : Prop :=
  LvK (Pnx (PK ka)) h2 c2 lam2 kap2 lo2 M2 ent k02 D02 /\
  15 * kap2 = (1 - lam2) * (60 + EXK ka 0 + phiK ka 0) + (EXK ka 1 - EXK ka 0 + (phiK ka 1 - phiK ka 0)) * tauF (crK ka) /\
  (kap2 + (lam2 - 1) * c2) mod mZ h2 = 0.
Definition upP (P : nat) (lam kap M : Z) (up : Z -> Z -> list lev -> option (N * list lev)) (kc0 jc kk : nat) :
  Z -> Z -> option lst -> list lev -> option (N * lst * list lev) :=
  upL lam kap M (KR P) (lin3d25_window.UoN P + lin3s6_kd.KdC P) (128 * 4 ^ Z.of_nat P) (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
      (psi (FE (2 * S P + 2) tE) 0) (Z.of_nat (lin3m2_ahalf.cOv (2 * S P + 2))) (MRof P M) (B0of P M)
      (4 * Z.of_nat (2 * S P + 2) + 8) (5 * 4 ^ Z.of_nat (2 * S P + 2)) (CD P) (lin3e16_child.FF (2 * P + 3)) (Z.of_nat (2 * P + 3))
      (psi (FO (2 * (2 * P + 3) + 3) tE) 0)
      (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3)))
      (Z.of_nat (debc (2 * P + 3)) + U16' P) (6 * lin3e0_fastphi.LpF P)%N (2 * S P + 2)%nat up kc0 jc kk.
Theorem upP_ok P h c lam kap lo M ent k0 D0 up kc0 jc kk : LvK P h c lam kap lo M ent k0 D0 ->
  (forall X r z Y1 z', up X r z = Some (Y1, z') -> AscV (Pnx P) X r z Y1 z') ->
  forall X r lv z3 Y1 lv' z3', upP P lam kap M up kc0 jc kk X r lv z3 = Some (Y1, lv', z3') -> PreZ P h c lam kap lo M r lv ->
  AscV P X r (zoneOf P lv z3) Y1 (zoneOf P (Some lv') z3') /\ InvL P h c lam kap lo M lv' /\
  match rsOf lv' with [] => True | x :: _ => x = r end.
Proof.
  intros HK Hup X r lv z3 Y1 lv' z3' H HPre.
  assert (HP1 : (1 <= 2 * P + 3)%nat) by lia.
  assert (HU : 0 <= U16' P) by (rewrite U16'_fast; apply hu16c_gen; lia).
  exact (upL_ok P h c lam kap lo M ent k0 D0 HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
           eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (debB_all _ HP1) HU up Hup
           kc0 jc kk X r lv z3 Y1 lv' z3' H HPre).
Qed.
