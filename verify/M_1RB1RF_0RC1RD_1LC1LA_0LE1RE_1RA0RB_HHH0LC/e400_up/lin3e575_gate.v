From L3 Require lin3e20_zone lin3e229_hit lin3e272_gate lin3e481_width lin3e514_deficit lin3e531_accept lin3e567_class lin3e575_fit lin3e575_mod lin3e575_prices lin3e575_words.
From Coq Require Import Arith Lia NArith ZArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e20_zone lin3e481_width.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e514_deficit.
Local Open Scope Z_scope.
Local Opaque lin3e522_turn.stretched.
From L3 Require Import lin3e229_hit.
Local Open Scope Z_scope.
Local Opaque lin3e522_origin.highAge hitY.
From L3 Require Import lin3e531_accept.
From Coq Require Import Znumtheory.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e252_poly.weight4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e567_class lin3e575_prices lin3e575_fit lin3e575_words lin3e272_gate lin3e575_mod.
Local Open Scope Z_scope.
Definition acceptsFrozen n x := exists h,
 frozenGate n h h 0 (Z.to_N x mod 4^N.of_nat (S h))=true.
Theorem frozen_history k a b j x :
 (60<=k)%nat -> (8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a)%nat ->
 let Y:=hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x in
 0<=Y -> acceptsFrozen (size4 k) Y.
Proof.
 intros K J Y X.
 destruct (fitted_width k (2+2*a) b j K J) as (t & r & w & B & Z0).
 set (h:=(k+r-1)%nat). exists h.
 destruct (frozen_space k t r w K B) as ((L & U & V & _) & G). fold h in L,U,V,G.
 destruct (amount4_fit k t r w K B) as (y & E & A & D).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (k+r)%nat by (unfold h;lia). exact D. }
 pose proof (mod_price _ _ _ X (crossing_residue k a b j x h w _ K U Z0 E) ltac:(lia)) as R.
 destruct (frozen_words k t r w y B E M) as (W & S0 & T & F & C).
 rewrite R.
 refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
