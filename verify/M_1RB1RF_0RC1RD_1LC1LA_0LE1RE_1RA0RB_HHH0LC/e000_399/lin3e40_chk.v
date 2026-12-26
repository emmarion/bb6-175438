From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_law lin3e30_carry lin3e30_e2c lin3e34_tr lin3e35_cst lin3e36_deb lin3e38_up lin3e38_inv lin3e40_lvg.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem upPG_ok cl P h c lam kap lo M ent k0 D0 up kc0 jc kk : LvG cl P h c lam kap lo M ent k0 D0 ->
  (forall X r z Y1 z', up X r z = Some (Y1, z') -> AscV (Pnx P) X r z Y1 z') ->
  forall X r lv z3 Y1 lv' z3', upP P lam kap M up kc0 jc kk X r lv z3 = Some (Y1, lv', z3') -> PreZ P h c lam kap lo M r lv ->
  AscV P X r (zoneOf P lv z3) Y1 (zoneOf P (Some lv') z3') /\ InvL P h c lam kap lo M lv' /\
  match rsOf lv' with [] => True | x :: _ => x = r end.
Proof.
  intros HK Hup X r lv z3 Y1 lv' z3' H HPre.
  assert (HP1 : (1 <= 2 * P + 3)%nat) by lia.
  assert (HU : 0 <= U16' P) by (rewrite U16'_fast; apply hu16c_gen; lia).
  exact (upG_ok cl P h c lam kap lo M ent k0 D0 HK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
           eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (debB_all _ HP1) HU up Hup
           kc0 jc kk X r lv z3 Y1 lv' z3' H HPre).
Qed.
