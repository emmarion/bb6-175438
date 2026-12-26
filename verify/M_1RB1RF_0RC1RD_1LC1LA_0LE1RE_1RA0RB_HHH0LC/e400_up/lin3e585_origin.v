From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e577_embed lin3e565_seed lin3e565_tail lin3e579_speed lin3e41_fin lin3e566_law lin3e572_real lin3e572_depth lin3e579_capital lin3e583_link lin3e583_depth lin3e578_four lin3e573_guard lin3e568_cut lin3e550_first lin3e576_lower lin3e576_reset lin3e584_cash lin3e516_order lin3e555_class lin3e437_six lin3e554_source lin3e585_odd.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition digits i := 3*speed (S i)-7.
Definition exactCash i f := odd_at (digits i) (15*cash f).
Lemma next_digits i : digits (S i)=speed (S i)*3+digits i.
Proof.
 unfold digits,speed. rewrite (Nat.pow_succ_r 2 (S i)) by lia.
 pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia)). lia.
Qed.
Lemma next_cash i x y I :
 routeLink I x y -> 1<=limit y -> dlam (desc x)=lamT (S i) ->
 exactCash i x -> exactCash (S i) y.
Proof.
 intros L U E A. unfold exactCash. rewrite (route_cash _ _ _ L U),next_digits,E.
 exact (transfer_digit _ _ _ _ A).
Qed.
Lemma second_digits k x :
 60<=k -> exactCash 0 (secondData k x).
Proof.
 intro K. unfold exactCash,cash,capital.
 change (odd_at 41 (15*vL (dlam (secondD k)) (dkap (secondD k)) (initialUpper k))).
 rewrite scale3_here,offset3_here. exact (base_digit k 0 K).
Qed.
Lemma fourth_digits k x y I :
 60<=k -> firstPrice k x -> firstThird k x y -> nextHeight k+3<=I ->
 exactCash 2 (fourthData k y).
Proof.
 intros K X Y C.
 pose proof (next_spare k K).
 pose proof (second_link k x I K X ltac:(lia)) as L.
 pose proof (third_link k x y I K X Y C) as T.
 assert (B:1<=thirdLength x) by (pose proof (proj1 (proj2 Y));lia).
 assert (U:1<=thirdLength y).
 { pose proof (proj1 (third_interval k x y K X Y)).
   pose proof (proj2 (third_tail y ltac:(lia))) as B0. unfold thirdDate in B0. lia. }
 refine (next_cash 1 _ _ _ (prior_link _ _ _ T) U eq_refl _).
 refine (next_cash 0 _ _ _ (prior_link _ _ _ (include_link _ _ _ L)) B _ (second_digits k x K)).
 change (dlam (secondD k)=lamT 1). rewrite scale3_here. exact lam3_T.
Qed.
