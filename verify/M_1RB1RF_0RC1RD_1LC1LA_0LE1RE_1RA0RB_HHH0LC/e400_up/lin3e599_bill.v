From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e570_row lin3e573_land lin3e42_fast lin3e577_embed lin3e565_tail lin3e267_class lin3e38_lvl lin3e270_range lin3e35_kap lin3e40_w3 lin3e41_fin lin3e572_real lin3e581_range lin3e579_capital lin3e583_link lin3e578_four lin3e573_guard lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e597_link lin3e598_band lin3e568_lead lin3e598_cash lin3e588_cost lin3e588_part lin3e588_local lin3e591_child lin3e593_free lin3e583_four lin3e582_route lin3e585_origin lin3e585_hit lin3e437_six lin3e516_order lin3e566_law lin3e554_source lin3e596_digit lin3e596_link lin3e596_reserve lin3e598_fund.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma digits_start k x :
 7<=k -> exactCash 0 (secondData k x).
Proof.
 intro K. unfold exactCash,cash,capital.
 change (odd_at 41 (15*vL (dlam (secondD k)) (dkap (secondD k)) (initialUpper k))).
 rewrite scale3_here,offset3_here. exact (initial_digit k 0 ltac:(lia)).
Qed.
Lemma digits_four k x y I :
 7<=k -> firstPrice k x -> thirdLimit k x y -> nextHeight k+3<=I ->
 exactCash 2 (fourthData k y).
Proof.
 intros K X Y C.
 pose proof (proj2 (reserve_prices k)).
 pose proof (regular_link k x I ltac:(lia) X ltac:(lia)) as L.
 pose proof (regular_third_link k x y I K X Y C) as T.
 assert (B:1<=thirdLength x) by (pose proof (proj1 (proj2 Y));pose proof (proj1 Y);lia).
 assert (U:1<=thirdLength y).
 { pose proof (regular_span k x y K X Y). lia. }
 refine (next_cash 1 _ _ _ (prior_link _ _ _ T) U eq_refl _).
 refine (next_cash 0 _ _ _ (prior_link _ _ _ (include_link _ _ _ L)) B _ (digits_start k x K)).
 change (dlam (secondD k)=lamT 1). rewrite scale3_here. exact lam3_T.
Qed.
Lemma initial_route k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 initialBill (profile k 0) (amount k 0).
Proof.
 intros K X Y. set (d:=profile k 0). set (r:=amount k 0).
 assert (W:forall u,1<=u<=4 -> rowFund d r u) by
   (intros u H;exact (first_funded k x y K X Y u ltac:(lia))).
 destruct (le_dec 60 k) as [T|T].
 - assert (Z0:firstThird k x y) by
    (apply (strict_limit k x y ltac:(lia) X Y);pose proof (far_price k x T X);lia).
   pose proof (ready_root k x y T X Z0) as D.
   assert (A:billFor k (altitude k 1+3) 0 9) by
    exact (conj (Nat.le_0_l _) (conj (le_n _) (nine_prices k K))).
   pose proof (cert_part k x y _ 0 9 T X Z0 D A (independent_tests k 9 0 (Nat.lt_0_succ 8))) as L.
   exact (part_charge k 0 T (Nat.le_0_l _) D (part_le k 0 5 9 ltac:(lia) L) W).
 - assert (D:LvD d) by (unfold d;rewrite profile_zero;apply fifth_ok;lia).
   assert (R:RegA (dP d)) by exact (regA_PL k 4 ltac:(lia)).
   pose proof (row_hit d r 1 R (proj2 (fourth_band k x y K X Y)) (fun h L=>W h ltac:(lia))) as Q.
   split;[exact W|]. split;[|exact (proj2 Q)].
   apply (accepted_route _ _ _ Q).
   set (i:=rowIndex 0). exists (childH k i),(childH k i),0.
   pose proof (digits_four k x y _ K X Y (le_n _)) as B. rewrite <-(initial_plan k y 0 0) in B.
   assert (J:2*S (childH k i)<=PbK k /\ childH k i<=PL k 2).
   { pose proof (P3_ka k ltac:(lia)). unfold i,childH,span,rowIndex,PbK,P0K,lK.
     pose proof (LpN_lin (k-1)). lia. }
   Local Opaque L3.lin3e270_range.span L3.lin3e584_row.profile.
 
 Local Opaque L3.lin3e573_land.hitAt L3.lin3e580_sound.allGate L3.lin3e573_order.capital L3.lin3e9_inv.mZ L3.lin3e516_order.odd_at L3.lin3e38_lvl.PL L3.lin3e35_kap.P0K L3.lin3e570_row.rowFund L3.lin3e93_sweep.p4 L3.lin3b1_jump.LpN Z.pow N.pow.
 apply (precise_hit k i (rowClass 0) (span k i) 0 0 0 r 1 ltac:(lia)
    ltac:(unfold i,rowIndex;lia) (proj1 J) (proj2 J) D (W 2 ltac:(lia)) (W 3 ltac:(lia)) (proj1 Q) B).
   change (S (childH k i)<=64*1+185).
   Local Transparent L3.lin3e270_range.span L3.lin3e584_row.profile.
 unfold i,rowIndex,childH,span. lia.
 Local Opaque L3.lin3e270_range.span L3.lin3e584_row.profile.
Qed.
Local Transparent L3.lin3e573_land.hitAt L3.lin3e580_sound.allGate L3.lin3e573_order.capital L3.lin3e9_inv.mZ L3.lin3e516_order.odd_at L3.lin3e38_lvl.PL L3.lin3e35_kap.P0K L3.lin3e570_row.rowFund L3.lin3e93_sweep.p4 L3.lin3b1_jump.LpN Z.pow N.pow.
