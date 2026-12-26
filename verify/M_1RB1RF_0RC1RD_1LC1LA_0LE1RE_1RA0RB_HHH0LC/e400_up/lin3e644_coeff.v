From L3 Require lin3e27_geo lin3e302_pure lin3e302_slope lin3e39_inst lin3e40_w4 lin3e508_dist lin3e555_order lin3e579_speed lin3e584_row lin3e591_orbit lin3e591_transfer lin3e592_gain lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e39_inst lin3e40_w4 lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque factor lamNext lamT kapT lin3e305_room.row_scale.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e555_order.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.capital lin3e570_row.rowPrice lin3e566_weight.childWeight.
From L3 Require Import lin3e579_speed lin3e508_dist lin3e9_inv lin3e591_transfer lin3e591_orbit lin3e592_gain lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lamT factor.
Definition baseGain l h := slope l 0 0*gainAt l (h-1) (h/2-1).
Definition coeff z A := 1<=A<=adjustment z /\ (15|A) /\ (p4 (speed (S (rowIndex z)))|A).
Local Transparent factor lamNext.
Lemma adjust_step h P l V A t :
 (t<P)%nat -> offsetAt t l V A ->
 offsetAt t (lamNext l) (factor P l*(gainAt l (h-1) (h/2-1)*V)) (baseGain l h*A).
Proof.
 intros H [q E]. destruct (slope_origin l t P H) as [b B].
 unfold factor,lin3e302_pure.multiplier. rewrite B.
 assert (L:lamNext l-1=spread l*(l-1)) by (unfold spread,lamNext,muL;ring).
 set (g:=gainAt l (h-1) (h/2-1)).
 exists (spread l*g*(slope l 0 0*q+b*(15*V))).
 rewrite L. unfold baseGain. fold g.
 replace (15*(spread l*(slope l 0 0+b*mZ t)*(g*V))) with
    (spread l*g*(slope l 0 0+b*mZ t)*(15*V)) by ring.
 rewrite E. ring.
Qed.
Lemma base_bounds l h :
 2<=l -> (h=3 \/ h=5)%nat -> 1<=baseGain l h<=gainDown l.
Proof.
 intros L H.
 assert (M:2<=muL l) by (unfold muL;lia).
 assert (X:1<=slope l 0 0).
 { assert (F:slope l 0 0=muL l^2*(1+4*l)*(1+l*muL l)) by (unfold slope,lamNext;ring).
   rewrite F. assert (0<muL l^2*(1+4*l)*(1+l*muL l)) by
     (repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;nia). lia. }
 unfold baseGain,gainDown. rewrite <-Z.mul_assoc.
 split.
 - assert (0<slope l 0 0*gainAt l (h-1) (h/2-1)) by
    (unfold gainAt;repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;lia). lia.
 - apply Z.mul_le_mono_nonneg_l;[lia|].
   rewrite <-(Z.pow_1_r (muL l)) at 1.
   change (gainAt l (h-1) (h/2-1)<=gainAt l 4 1).
   destruct H as [->| ->];apply gain_order;try assumption;cbn;lia.
Qed.
Lemma coeff_next z A h :
 coeff z A -> (h=3 \/ h=5)%nat ->
 coeff (S z) (baseGain (lamT (S (rowIndex z))) h*A).
Proof.
 intros [F [T D]] H. set (i:=S (rowIndex z)).
 split;[exact (product_range _ _ _ _ (base_bounds _ h (lamT_ge i) H) F)|].
 split;[apply Z.divide_mul_r;exact T|].
 apply Z.divide_mul_l. unfold baseGain. apply Z.divide_mul_r.
 change (p4 (speed (S i)) | gainAt (lamT i) (h-1) (h/2-1)).
 destruct (scale_fours i) as [q Q]. rewrite <-p4_eq in Q.
 replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
 rewrite quad_plus. unfold gainAt. apply Z.divide_mul_r.
 destruct H as [->| ->].
 - change (Z.of_nat (3-1-(3/2-1))) with 2. exists (q^2). rewrite Q. ring.
 - change (Z.of_nat (5-1-(5/2-1))) with 3. exists (q^3*p4 (speed i)). rewrite Q. ring.
Qed.
