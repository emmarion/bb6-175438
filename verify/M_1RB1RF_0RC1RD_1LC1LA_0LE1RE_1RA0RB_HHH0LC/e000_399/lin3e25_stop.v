From BusyCoq Require BB62 Helper.
From L3 Require lin3m3_ovf lin3s10_core.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d26_debris lin3b2_rle lin3b2_sim lin3m2_ahalf lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma dstk_snoc' Ms : forall m, dstk (Ms ++ [m]) = [2; 3 + m] ++ dstk Ms.
Proof.
  induction Ms as [|a Ms IH]; intro m; [reflexivity|].
  cbn [app dstk]. rewrite IH. cbn [app]. reflexivity.
Qed.
Lemma RS_S p a b xq k0 Fb0 R0 d :
  RS p a b xq k0 Fb0 R0 (S d) =
  WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gOf p (xq (k0 + d)) (FbS p a b xq k0 Fb0 d))) *> RS p a b xq k0 Fb0 R0 d.
Proof. reflexivity. Qed.
Lemma WOvR_den Pb Y r : den (rle_cells (lin3s10_core.WOvC Pb) ++ Y) r = WOv Pb *> den Y r.
Proof. rewrite den_app, rle_cells_den, lin3s10_core.WOvC_eq, lin3m3_ovf.WOvN_eq. reflexivity. Qed.
Local Open Scope Z_scope.
Section StopF.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Lemma FbS_FbQ k0w jw j0 k0 n Fb0 : winsB p k0w jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  (2 * (k0 + n) + kap + 2 <= S p)%nat -> bodyB p c K kap gA0 gB0 NA NB k0 n Fb0 = true ->
  forall d, (d <= n)%nat -> FbS p gAn gBn (xqN kap) k0 Fb0 d = FbQ p c K kap gA0 gB0 k0 Fb0 d.
Proof using Hp HgA HgB HC HK.
  intros HW Hk HP Hj HB. unfold bodyB in HB. apply andb_prop in HB as [HB1 HB2].
  assert (HAff : forall i, (i < k0 + n - 1)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. apply (affL_ok p c gA0 gB0 Hp (k0 + n - 1) O HB1). lia. }
  pose proof (spL_ok p c K kap gA0 gB0 NA NB Hp n k0 Fb0 HB2) as HSp.
  intros [|d] Hd; [reflexivity|]. cbn [FbS FbQ]. unfold FbS.
  apply (cyc_ok p c K kap gA0 gB0 NA NB Hp HgA HgB HC HK k0w jw j0 (k0 + d) (FbQ p c K kap gA0 gB0 k0 Fb0 d) HW Hk HP);
    [lia | | apply HSp; lia].
  intros i Hi. apply HAff. lia.
Qed.
End StopF.
