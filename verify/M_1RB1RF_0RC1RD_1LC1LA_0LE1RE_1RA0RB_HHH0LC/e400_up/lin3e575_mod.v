From L3 Require lin3e20_zone lin3e223_place lin3e229_hit lin3e35_kap lin3e493_match lin3e507_bill lin3e508_dist lin3e514_deficit lin3e522_origin lin3e522_turn lin3e538_size lin3e567_class lin3e567_pair lin3e567_residue lin3e567_size lin3e575_fit lin3e575_scale lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e93_sweep.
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
From Coq Require Import Znumtheory.
From L3 Require Import lin3e538_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e252_poly.weight4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e567_pair lin3e567_class lin3e567_size lin3e567_residue lin3e575_fit lin3e575_scale lin3e93_sweep.
Local Open Scope Z_scope.
Lemma fitted_width k d b j :
 (60<=k)%nat -> (8<=d /\ b<=d /\ 4*j<=d)%nat ->
 exists t r w,frozenFit k t r w /\
 exists z,crossing4 d b j=w+z*mZ (k+r-1).
Proof.
 intros K (D & B & J). destruct (le_dec (k+14) (localSpan d)) as [L|L].
 - exists 14%nat,14%nat,0. split.
   + unfold frozenFit. change (p4 14) with 268435456. repeat split;try lia;exists 0;ring.
   + destruct (proj2 (crossing_shape d b j)) as [v V].
     replace (localSpan d) with ((k+14)+(localSpan d-(k+14)))%nat in V by lia.
     rewrite quad_plus in V. exists (v*p4 (localSpan d-(k+14))).
     unfold mZ. replace (S (k+14-1)) with (k+14)%nat by lia.
     rewrite <-p4_eq,V. ring.
 - exists (localSpan d-14)%nat,(span4 d b j),(crossing4 d b j). split;[apply fit_crossing;lia|].
   exists 0. ring.
Qed.
Local Transparent stretched.
Lemma walk_bill k a b j h :
 (60<=k)%nat -> (2*S h<=P0K k)%nat ->
 let d:=(2+2*a)%nat in
 exists u,15*(baseShift k-diagonalAge k a b j)=walkLow d b j+p4 k*walkHigh d b j+u*mZ h.
Proof.
 intros K W d. destruct (lifted_pair k a b j h K W) as (u & v & E & _).
 exists u. rewrite E. unfold d,walkLow,walkHigh,walkScale,scaled4,slopeBase,tilt,stretched,floorPart,variation. ring.
Qed.
Lemma crossing_residue k a b j x h w y :
 (60<=k)%nat -> (2*S h<=P0K k)%nat ->
 (exists z,crossing4 (2+2*a) b j=w+z*mZ h) ->
 15*y=(323285+87*w)+p4 k*(1600000+30*w) ->
 hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x mod mZ h=y mod mZ h.
Proof.
 intros K W [z B] Y.
 destruct (walk_bill k a b j h K W) as [u E].
 destruct (walk_bill k (a+2) (b+2) j h K W) as [v F].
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
