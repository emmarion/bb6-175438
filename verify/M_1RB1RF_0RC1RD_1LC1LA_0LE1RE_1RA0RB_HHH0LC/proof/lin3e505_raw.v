From L3 Require Import b2_to_r6_sym c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi e16_to_e16_chk e17_to_f74_low
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e503_to_e538_tests e505_to_e537_single m1_to_m2_reent.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3e9_unit lin3e9_inv lin3e16_child lin3e19_cert.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e11_inv lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge
 lin3e27_law lin3e28_cert lin3e30_carry lin3e30_lv2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e34_tr lin3e503_direct lin3e505_cross.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section BeforeAlignment.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvK P h c lam kap lo M ent k0 D0.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := 128 * 4 ^ Z.of_nat P.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let UKv := lin3d25_window.UoN P + lin3s6_kd.KdC P.
Let OG := OGc q K true.
Let PEv := PEc q K true.
Hypothesis P4 : (4<=P)%nat.
Let B0 := B0of P M.
Theorem raw_place X r rs Gx ob z : GI P M (rs, Gx, None, ob) -> legal P lo M r rs ->
  let l := newL P r rs in
  let g' := Z.to_N (gz Gx + 4 * last l 0 - K - UKv) in
  AscV P X r (lvOf P (rs, Gx, None, ob) :: z) (Z.to_N X) (lvOf P (l, L6, Some g', ob) :: z) /\
  GI P M (l, L6, Some g', ob).
Proof.
  intros HG HC. exact (lin3e525_raw.var_place lin3e15_inst.ucfz P h c lam kap lo M ent k0 D0 (lin3e40_lvg.LvK_LvG P h c lam kap lo M ent k0 D0 HKc) P4 X r rs Gx ob z HG (lin3e525_pass.lower_tested P lo M r rs P4 HC)).
Qed.
Theorem raw_merge X r rs g z : GI P M (rs, L6, Some g, None) -> legal P lo M r rs ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let own := Z.to_N ((A + 1) * rl + OG) in
  let gB := Z.to_N (Z.of_N g - 4 - (A * rl + PEv - psi (FE PE tE) 0) - Z.of_nat (cOv PE)) in
  AscV P X r (lvOf P (rs, L6, Some g, None) :: z) (Z.to_N X) (lvOf P (removelast l, own, None, Some gB) :: z) /\
  GI P M (removelast l, own, None, Some gB).
Proof.
  intros HG HC. exact (lin3e525_raw.var_merge lin3e15_inst.ucfz P h c lam kap lo M ent k0 D0 (lin3e40_lvg.LvK_LvG P h c lam kap lo M ent k0 D0 HKc) P4 X r rs g z HG (lin3e525_pass.lower_tested P lo M r rs P4 HC)).
Qed.
Theorem raw_carry X r rs g gf z (kc0 jc kk : nat) Y1 z' : GI P M (rs, L6, Some g, Some gf) -> legal P lo M r rs ->
  debB Pc = true ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  winC PE kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) = true ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf P (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf P (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  GI P M (removelast l, (Y1 - 2)%N, None, None).
Proof.
  intros HG HC. exact (lin3e525_raw.var_carry lin3e15_inst.ucfz P h c lam kap lo M ent k0 D0 (lin3e40_lvg.LvK_LvG P h c lam kap lo M ent k0 D0 HKc) P4 X r rs g gf z kc0 jc kk Y1 z' HG (lin3e525_pass.lower_tested P lo M r rs P4 HC)).
Qed.
End BeforeAlignment.
