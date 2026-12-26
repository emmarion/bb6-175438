From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e508_dist lin3e508_size lin3e510_size lin3e93_sweep lin3h15_base.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Definition spanT d := (20-2*lineOg+8*d)%nat.
Definition weight d j := 273537564925*muL lam2^Z.of_nat j * factorY (10-lineOg+4*d) (5-lineOg+2*d).
Definition baseA d j := 640+87*weight d j.
Definition baseB d j := 3200+30*weight d j.
Lemma weight_bound d j : (j<=S d)%nat ->
 1<=weight d j /\ 65536*weight d j<=p4 (widthR (spanT d)).
Proof.
 pose proof origin_range as OR_.
 intro J. destruct (factor_size (10-lineOg+4*d) (5-lineOg+2*d) ltac:(lia)) as (L & U).
 assert (P:1<=muL lam2^Z.of_nat j<=p4 (19*j)).
 { split.
   - pose proof (Z.pow_pos_nonneg (muL lam2) (Z.of_nat j) ltac:(unfold muL,lam2;lia) ltac:(lia)). lia.
   - rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia.
     apply Z.pow_le_mono_l;unfold muL,lam2;lia. }
 unfold weight. split;[nia|].
 apply Z.le_trans with (p4 (19+19*j+(8*(10-lineOg+4*d)+12))).
 - rewrite (quad_plus (19+19*j)),(quad_plus 19). change (p4 19) with 274877906944.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (19*j)) (Z.lt_le_incl _ _ (quad_pos _)) U).
   nia.
 - apply quad_le. unfold spanT,widthR. lia.
Qed.
Lemma weight_shape d j : (15|weight d j) /\ (p4 (spanT d)|weight d j).
Proof.
 pose proof origin_range as OR_.
 unfold weight,factorY. split.
 - exists (54707512985*muL lam2^Z.of_nat j*(493*1021^Z.of_nat (5-lineOg+2*d-2)*p4 (2*(10-lineOg+4*d)+5))). ring.
 - replace (2*(10-lineOg+4*d)+5)%nat with (5+spanT d)%nat by (unfold spanT;lia).
   rewrite (quad_plus 5). exists (273537564925*muL lam2^Z.of_nat j*(1479*1021^Z.of_nat (5-lineOg+2*d-2)*p4 5)). ring.
Qed.
End Line.
