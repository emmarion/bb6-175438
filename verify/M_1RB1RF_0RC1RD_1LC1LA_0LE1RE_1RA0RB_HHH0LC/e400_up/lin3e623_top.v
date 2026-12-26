From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e570_row lin3e42_fast lin3e565_tail lin3e521_scale lin3e38_lvl lin3e20_zone lin3e572_depth lin3e583_depth lin3e578_four lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e583_four lin3e598_fund lin3e597_height lin3e598_path lin3e570_tune lin3e583_pass lin3e599_bill lin3e583_five lin3e572_start lin3e615_leaf lin3e583_block lin3e570_ready lin3e537_cross lin3e623_chain lin3e623_room lin3e623_lift lin3e622_guard lin3e622_link lin3e570_slots lin3e573_scan.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma calls_leaf f d r n p I v :
 5<=dP d -> RegA (dP d) -> spacing (dP d) p ->
 rowFund d r 0 -> initialBill d r -> (forall i,i<=3 -> routePaid d r i) ->
 dP f=Pnx (dP d) -> RegA (dP f) -> loneAdmission f (childClock d r 0) ->
 21<=n -> routeStart d r I n p v ->
 callPlan (dP f) (childClock d r) (fun y=>sentAt d r 5 (N.of_nat y))
   (rowDataOf d r n p) v 4 (dbHeight (dP d) p) (dvHeight (dP d) p) 0 (dP d).
Proof.
 intros U R S0 B F L E K X H [N _].
 destruct (row_contact d r p v R S0 B N) as (u & Y & A & Q).
 destruct (route_first d r p u U R S0 F Y Q) as (z & w & W & D & V & O & J & T).
 split;[exact H|]. exists z,w. split.
 - exact (route_include _ _ _ _ _ _ _ _ _ _
    (row_join (dP d) (rowIn d r) 0 1 3 _ _ _ _ _ _ _ _ _ A W)).
 - split;[exact V|]. split;[exact J|]. intros y M.
   exact (first_caller d r y f _ R E K X L M
      (paid_slots d r z w y R (route_lv d r 0 (L 0 ltac:(lia))) M D O T)).
Qed.
Theorem top_three k x y I v :
 7<=k -> firstPrice k x -> thirdLimit k x y -> routeFrom (fourthData k y) I v ->
 callPlan (dP (profile k 1)) (newClock k) (firstSend k) (fourthData k y) v 4 (contactHeight k) (altitude k 1) 0 (PL k 4).
Proof.
 intros K X Y. rewrite clock_equal. rewrite <-(initial_plan k y 0 0).
 assert (R:RegA (dP (profile k 0))) by exact (regA_PL k 4 ltac:(lia)).
 assert (A:loneAdmission (profile k 1) (childClock (profile k 0) (amount k 0) 0)).
 { rewrite <-clock_equal. unfold newClock. change (loneAdmission (profile k 1) (amount k 1)).
   apply (proj1 (lone_funded _ _)). exact (proj2 (proj2 (proj2 (first_three k K))) 0 ltac:(lia)). }
 unfold firstSend. exact (calls_leaf (profile k 1) (profile k 0) (amount k 0) (thirdLength y) (nextHeight k) I v
    ltac:(pose proof (proj1 (proj1 R));lia) R (entry_spacing k K)
    (first_funded k x y K X Y 0 ltac:(lia)) (initial_route k x y K X Y)
    (three_calls k K) (proj1 (profile_next k 0)) (regA_PL k 5 ltac:(lia)) A (long_room k x y K X Y)).
Qed.
