From L3 Require lin3e20_zone lin3e223_place lin3e229_hit lin3e236_deposit lin3e252_amount lin3e252_formula lin3e252_range lin3e27_geo lin3e35_kap lin3e39_inst lin3e493_match lin3e507_bill lin3e514_deficit lin3e522_origin lin3e522_turn lin3e538_residue lin3e538_size lin3e555_age lin3e567_class lin3e567_pair lin3e567_size lin3e575_scale lin3e596_variation lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e493_match lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e507_bill lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_origin lin3e522_turn lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque stretched.
From L3 Require Import lin3e229_hit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque highAge hitY.
From L3 Require Import lin3e555_age.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e252_amount lin3e252_formula lin3e252_range lin3e236_deposit lin3e538_residue lin3e538_size lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque budget4 lift4 lam3 kap3K lin3e252_poly.weight4 lamT kapT.
From L3 Require Import lin3e567_pair lin3e567_class lin3e567_size lin3e575_scale lin3e596_variation lin3e93_sweep.
Local Open Scope Z_scope.
Lemma transfer_regular k a b h :
 (6<=k)%nat -> (2*S h<=P0K k)%nat ->
 let y:=budget4 k (ageValue k a b) in
 exists u v,15*(baseShift k-y)=slopeBase k+tilt k a b+u*mZ h /\
  15*vL (lamT 2) (kapT k 2) y= -(lamT 2-1)*tilt k a b+v*mZ h.
Proof.
 intros K W y. destruct (regular_pair k a b h K W) as (u & v & E & V).
 set (P:=upstairs k). assert (T:(S h<=P)%nat) by (unfold P,upstairs,upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold (mZ h) in Q.
 destruct (lift4_zero (4^Z.of_nat P)) as [z Z0].
 unfold y. rewrite (fourth_factor k _ ltac:(lia)),(fourth_shift k _ ltac:(lia)),(cost_const4 k ltac:(lia)).
 change (front3 k) with P. rewrite Z0,Q.
 unfold baseShift. fold P. replace (Z.of_nat (Pnx P)) with (4*Z.of_nat P+8) by (unfold Pnx;lia).
 exact (update_charge (Z.of_nat P) _ _ _ q z _ _ _ _ (lift4 0) _ _ _ E V fourth_weight).
Qed.
Lemma lift_regular k a b j h :
 (6<=k)%nat -> (2*S h<=P0K k)%nat ->
 let y:=diagonalAge k a b j in let A:=muL (lamT 2)^Z.of_nat j*tilt k a b in
 exists u v,15*(baseShift k-y)=slopeBase k+A+u*mZ h /\
  15*vL (lamT 2) (kapT k 2) y= -(lamT 2-1)*A+v*mZ h.
Proof.
 intros K W. induction j as [|j IH].
 - cbv zeta. change (muL (lamT 2)^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (transfer_regular k a b h K W).
 - destruct IH as (u & v & E & V).
   exists (u-4*v),(muL (lamT 2)*v). cbv zeta.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc.
   exact (age_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Local Transparent stretched.
Lemma walk_regular k a b j h :
 (6<=k)%nat -> (2*S h<=P0K k)%nat ->
 let d:=(2+2*a)%nat in
 exists u,15*(baseShift k-diagonalAge k a b j)=walkLow d b j+p4 k*walkHigh d b j+u*mZ h.
Proof.
 intros K W d. destruct (lift_regular k a b j h K W) as (u & v & E & _).
 exists u. rewrite E. unfold d,walkLow,walkHigh,walkScale,scaled4,slopeBase,tilt,stretched,floorPart,variation. ring.
Qed.
Lemma cross_regular k a b j x h w y :
 (6<=k)%nat -> (2*S h<=P0K k)%nat ->
 (exists z,crossing4 (2+2*a) b j=w+z*mZ h) ->
 15*y=(323285+87*w)+p4 k*(1600000+30*w) ->
 hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x mod mZ h=y mod mZ h.
Proof.
 intros K W [z B] Y.
 destruct (walk_regular k a b j h K W) as [u E].
 destruct (walk_regular k (a+2) (b+2) j h K W) as [v F].
 replace (2+2*(a+2))%nat with (2+2*a+4)%nat in F by lia.
 change (mZ h) with (4^Z.of_nat (S h)) in *.
 rewrite <-(p4_eq (S h)),hit_low by (unfold upstairs,upperP,Pnx,PK;lia).
 rewrite p4_eq. apply (cancel15 _ _ _ (-u-4*v-z*(87+30*p4 k))).
 unfold crossing4 in B. unfold walkLow,walkHigh,baseShift,mZ in *.
 ring_simplify in E. ring_simplify in F.
 assert (A:87*walkScale (2+2*a) b j+348*walkScale (2+2*a+4) (b+2) j+
    30*p4 k*walkScale (2+2*a) b j+120*p4 k*walkScale (2+2*a+4) (b+2) j=
    (87+30*p4 k)*(w+z*4^Z.of_nat (S h))).
 { rewrite <-B. ring. }
 ring_simplify in A. ring_simplify in Y. ring_simplify. lia.
Qed.
