From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e116_abs lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem absorb_large Hd q Iv p (o : bool) (g : N) : 16*Z.of_nat q+24<=2*4^Z.of_nat (S (S p))-2 -> 4*Z.of_nat q+8<=lval Hd q Iv ->
  8 * 4 ^ Z.of_nat (S p) <= 15 * lval Hd (S q) (I1of Iv p) ->
  vobj (KE, Hd, q, Iv) (if o then OA (dtsN (S (S p))) g else OT (dtsN (S (S p))) g) =
  Some (if o then (KV, Hd, (3 + (S p + S q))%nat, 64 * trv (S p) (I1of Iv p) + 80 - Z.of_N g)
        else (K1, Hd, (2 + (S p + S q))%nat, 16 * trv (S p) (I1of Iv p) + 16 - Z.of_N g)).
Proof.
  intros Hb3 HL HT.
  assert (E1 : vmk (KE, Hd, q, Iv) (6 * lin3e0_fastphi.LpF (S p)) = Some (KE, Hd, S q, I1of Iv p)).
  { unfold vmk, I1of. rewrite sixLz. cbv zeta.
    repeat match goal with |- context[(?a <=? ?b)%Z] =>
      rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
    destruct (bres Iv) as [|[|[|[|b]]]];reflexivity. }
  assert (Hb1 : bres (I1of Iv p) = 2%nat) by (apply bres2, bres_step).
  assert (E2 : vtrain (KE, Hd, q, Iv) (dtsN (S (S p))) = Some (KE, Hd, (S p + S q)%nat, trv (S p) (I1of Iv p))).
  { rewrite dtsN_S. cbn [vtrain]. rewrite E1. rewrite (vtrain_dts KE (or_intror eq_refl) Hd p (S q) _ Hb1).
    rewrite (thr_suff p (lval Hd (S q) (I1of Iv p)) HT). reflexivity. }
  pose proof (lval_trv Hd p (S q) _ Hb1) as EL.
  assert (E16 : 16 ^ Z.of_nat (S p) = 4 ^ Z.of_nat (S p) * 4 ^ Z.of_nat (S p)).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  assert (Ha : 1 <= 4 ^ Z.of_nat (S p)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)); lia).
  assert (HLe : 0 <= lval Hd (S p + S q) (trv (S p) (I1of Iv p))).
  { rewrite E16 in EL. revert EL HT Ha. generalize (4 ^ Z.of_nat (S p)), (lval Hd (S q) (I1of Iv p)),
      (lval Hd (S p + S q) (trv (S p) (I1of Iv p))). clear. intros a L1 L2 EL HT Ha. nia. }
  assert (E3 : (0 <=? lval Hd (S p + S q) (trv (S p) (I1of Iv p))) = true) by (apply Z.leb_le; exact HLe).
  destruct o; cbn [vobj]; rewrite E2; unfold vend; rewrite (bres_trv p (I1of Iv p)), E3; reflexivity.
Qed.
