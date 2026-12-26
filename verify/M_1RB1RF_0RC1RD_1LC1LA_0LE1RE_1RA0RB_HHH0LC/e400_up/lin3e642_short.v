From L3 Require lin3e267_class lin3e267_landing lin3e270_range lin3e35_kap lin3e38_lvl lin3e40_w3 lin3e41_tow lin3e42_fast lin3e550_first lin3e565_tail lin3e570_row lin3e572_depth lin3e573_guard lin3e573_land lin3e573_order lin3e573_scan lin3e578_four lin3e579_age lin3e579_capital lin3e579_class lin3e579_late lin3e579_tower lin3e581_range lin3e581_tests lin3e583_depth lin3e583_link lin3e584_plan lin3e584_row lin3e585_hit lin3e588_cost lin3e597_cut lin3e597_link lin3e598_cash lin3e598_fund lin3e598_path lin3e599_bill lin3e616_band lin3e642_pay.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e579_class lin3e570_row lin3e579_age lin3e573_scan lin3e573_land lin3e42_fast lin3e565_tail lin3e579_late lin3e579_tower lin3e267_class lin3e38_lvl lin3e270_range lin3e267_landing lin3e35_kap lin3e40_w3 lin3e581_range lin3e572_depth lin3e579_capital lin3e581_tests lin3e578_four lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e597_link lin3e598_cash lin3e588_cost lin3e585_hit lin3e598_fund lin3e598_path lin3e599_bill lin3e583_link lin3e573_order lin3e616_band lin3e583_depth.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt.
From L3 Require Import lin3e642_pay.
Local Open Scope nat_scope.
Local Opaque visits_left.
Local Transparent profile amount altitude.
Definition paidLink k a :=
 routeLink (altitude k 1+3) (rowAt k 0 (visits_left (S a))) (rowAt k 1 (visits_left a)).
Lemma short_tests k a x y :
 k=a+7 -> k<60 -> firstPrice k x -> thirdLimit k x y ->
 fundedTests (profile k 0) (amount k 0) (visits_left a).
Proof.
 intros E W X Y. assert (K:7<=k) by lia. set (d:=profile k 0). set (r:=amount k 0).
 pose proof (upper_range k a x y E X Y) as F.
 pose proof (proj2 (fourth_band k x y K X Y)) as B.
 pose proof (regular_third_link k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (H:1<=limit (fourthData k y)) by
    (change (1<=thirdLength y);pose proof (regular_span k x y K X Y);lia).
 pose proof (cash_aligned _ _ _ 2 T H eq_refl ltac:(change (S (k+11)<=96);lia)) as A.
 rewrite <-(initial_plan k y 0 0) in A. cbv beta iota zeta delta [desc base planned] in A.
 assert (D:LvD d) by (unfold d;rewrite profile_zero;apply fifth_ok;lia).
 assert (R:RegA (dP d)) by exact (regA_PL k 4 ltac:(lia)).
 assert (Q:compatible d).
 { unfold d. rewrite profile_zero. exact (generated_class k 2 (rowClass 0) (k+11) 0 0 0 ltac:(lia) (bound5 k ltac:(lia))). }
 assert (V:forall u,u<=maxAge (visits_left a) -> individualTests d r u).
 { intros u U. apply (aligned_tests d r (visits_left a) u D eq_refl R B F U).
   apply (proj2 (youngest _ r u D Q)). exact (age_grows _ _ 0 _ (Nat.le_0_l _) A). }
 split;[exact F|]. split;[exact V|]. intros l L.
 set (u:=1+4*l).
 assert (Z0:forall h,S u<=h<=u+3 -> rowFund d r h).
 { intros h J. assert (I0:h<=maxAge (visits_left a)) by (unfold u,maxAge in *;lia).
   exact (fund_range d r (visits_left a) h D R B F I0 (V h I0)). }
 pose proof (row_hit d r u R B Z0) as Hit.
 set (i:=rowIndex 0). exists (childH k i),(childH k i),0.
 pose proof (digits_four k x y _ K X Y (le_n _)) as Digit. rewrite <-(initial_plan k y 0 0) in Digit.
 assert (J:2*S (childH k i)<=PbK k /\ childH k i<=PL k 2).
 { pose proof (P3_ka k ltac:(lia)). unfold i,childH,span,rowIndex,PbK,P0K,lK.
   pose proof (LpN_lin (k-1)). lia. }
 Local Opaque L3.lin3e270_range.span L3.lin3e584_row.profile.
 
 Local Opaque L3.lin3e573_land.hitAt L3.lin3e580_sound.allGate L3.lin3e573_order.capital L3.lin3e9_inv.mZ L3.lin3e516_order.odd_at L3.lin3e38_lvl.PL L3.lin3e35_kap.P0K L3.lin3e570_row.rowFund L3.lin3e93_sweep.p4 L3.lin3b1_jump.LpN Z.pow N.pow.
 apply (precise_hit k i (rowClass 0) (span k i) 0 0 0 r u ltac:(lia)
   ltac:(unfold i,rowIndex;lia) (proj1 J) (proj2 J) D
   (Z0 (S u) ltac:(lia)) (Z0 (S (S u)) ltac:(lia)) (proj1 Hit) Digit).
 change (S (childH k i)<=64*(S u-S u/2)+185).
 Local Transparent L3.lin3e270_range.span L3.lin3e584_row.profile.
 unfold i,rowIndex,childH,span. lia.
 Local Opaque L3.lin3e270_range.span L3.lin3e584_row.profile.
Qed.
Local Transparent L3.lin3e573_land.hitAt L3.lin3e580_sound.allGate L3.lin3e573_order.capital L3.lin3e9_inv.mZ L3.lin3e516_order.odd_at L3.lin3e38_lvl.PL L3.lin3e35_kap.P0K L3.lin3e570_row.rowFund L3.lin3e93_sweep.p4 L3.lin3b1_jump.LpN Z.pow N.pow.
Lemma short_link k a x y :
 k=a+7 -> k<60 -> firstPrice k x -> thirdLimit k x y -> paidLink k a.
Proof.
 intros E W X Y. assert (K:7<=k) by lia. apply numeric_link.
 split;[exact (profile_next _ _)|]. split;[reflexivity|]. split;[reflexivity|].
 split;[change (LvD (profile k 0));rewrite profile_zero;apply fifth_ok;lia|].
 split;[exact (regA_PL k 4 ltac:(lia))|].
 split;[exact (proj2 (fourth_band k x y K X Y))|].
 split;[exact (conj (entry_spacing k K) (conj (linked_space k K) (conj (Nat.eq_le_incl _ _ (eq_sym (last_age a))) (le_n _))))|].
 exact (short_tests k a x y E W X Y).
Qed.
