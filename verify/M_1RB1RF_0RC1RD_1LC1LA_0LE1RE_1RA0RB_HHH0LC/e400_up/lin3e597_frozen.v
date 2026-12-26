From L3 Require lin3e20_zone lin3e223_place lin3e229_hit lin3e35_hcr lin3e35_kap lin3e481_width lin3e508_dist lin3e510_spans lin3e511_price lin3e514_deficit lin3e531_accept lin3e567_class lin3e567_size lin3e575_fit lin3e575_gate lin3e575_prices lin3e575_scale lin3e597_fixed lin3e597_res lin3e93_sweep lin3e9_inv.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e508_dist lin3e35_hcr lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e223_place lin3e481_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e511_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e229_hit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge hitY.
From L3 Require Import lin3e531_accept.
From Coq Require Import Znumtheory.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e252_poly.weight4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e567_class lin3e567_size lin3e575_prices lin3e575_fit lin3e510_spans lin3e575_scale lin3e575_gate lin3e597_res lin3e597_fixed lin3e93_sweep.
Local Open Scope Z_scope.
Theorem regular_frozen k a b j x :
 (7<=k)%nat -> (8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a)%nat ->
 let Y:=hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x in
 0<=Y -> acceptsFrozen (size4 k) Y.
Proof.
 intros K J Y X.
 destruct (le_dec 60 k) as [T|T];[exact (frozen_history k a b j x T J X)|].
 set (h:=(k+15-1)%nat). exists h.
 pose proof (lK_Z k ltac:(lia)) as B. rewrite <-p4_eq in B.
 pose proof (scale_bound k ltac:(lia)) as I.
 pose proof (upper_level k ltac:(lia)) as P.
 pose proof (quad_pos k) as Q.
 assert (Space:(4<=h /\ 2*S h<=P0K k /\ 2*h+h+2<=size4 k /\ S h<=Pnx (upstairs k))%nat).
 { unfold size4,h,upstairs,upperP,Pnx,PK,P0K in *. lia. }
 destruct Space as (L & U & V & _).
 assert (G:8*Z.of_nat (size4 k)+7<=p4 h).
 { unfold h. replace (k+15-1)%nat with (k+14)%nat by lia.
   rewrite quad_plus. change (p4 14) with 268435456. unfold size4,upstairs,Pnx. lia. }
 set (y:=(128219+320000*lK k)%N).
 assert (E:15*Z.of_N y=323285+p4 k*1600000).
 { unfold y. rewrite N2Z.inj_add,N2Z.inj_mul. lia. }
 assert (A:4*Z.of_nat (size4 k)+7<=Z.of_N y) by (unfold size4,upstairs,Pnx;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (k+15)%nat by (unfold h;lia). rewrite quad_plus. change (p4 15) with 1073741824. lia. }
 assert (Z0:exists z,crossing4 (2+2*a) b j=0+z*mZ h).
 { set (d:=(2+2*a)%nat) in *.
   destruct (proj2 (crossing_shape d b j)) as [v W].
   replace (localSpan d) with ((k+15)+(localSpan d-(k+15)))%nat in W by (unfold localSpan;lia).
   rewrite quad_plus in W. exists (v*p4 (localSpan d-(k+15))).
   unfold mZ. replace (S h) with (k+15)%nat by (unfold h;lia). rewrite <-p4_eq,W. ring. }
 pose proof (mod_price _ _ _ X (cross_regular k a b j x h 0 _ ltac:(lia) U Z0 E) ltac:(lia)) as R.
 clear T.
 destruct (regular_frozen_words k y K E M) as (W & S0 & T & F & C).
 rewrite R.
 refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
