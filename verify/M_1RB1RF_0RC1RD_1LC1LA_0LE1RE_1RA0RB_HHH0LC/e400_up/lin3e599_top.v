From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e570_row lin3e42_fast lin3e565_tail lin3e521_scale lin3e572_depth lin3e583_depth lin3e578_four lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e598_cash lin3e583_four lin3e598_fund lin3e597_height lin3e598_path lin3e570_tune lin3e583_pass lin3e599_lift lin3e599_bill lin3e583_five lin3e572_start.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pending_row d r n p I v :
 5<=dP d -> RegA (dP d) -> spacing (dP d) p ->
 rowFund d r 0 -> initialBill d r -> 4<n -> routeStart d r I n p v ->
 pendingReturn (rowDataOf d r n p) v 4 (dbHeight (dP d) p) (dvHeight (dP d) p).
Proof.
 intros U R S0 B F H [N _].
 destruct (row_contact d r p v R S0 B N) as (u & Y & A & Q).
 destruct (route_first d r p u U R S0 F Y Q) as (z & w & W & D & V & _).
 split;[exact H|]. exists z,w. split;[|exact V].
 exact (route_include _ _ _ _ _ _ _ _ _ _
    (row_join (dP d) (rowIn d r) 0 1 3 _ _ _ _ _ _ _ _ _ A W)).
Qed.
Theorem top_pending k x y I v :
 7<=k -> firstPrice k x -> thirdLimit k x y -> routeFrom (fourthData k y) I v ->
 pendingReturn (fourthData k y) v 4 (contactHeight k) (altitude k 1).
Proof.
 intros K X Y. rewrite <-(initial_plan k y 0 0).
 assert (R:RegA (dP (profile k 0))) by exact (regA_PL k 4 ltac:(lia)).
 exact (pending_row (profile k 0) (amount k 0) (thirdLength y) (nextHeight k) I v
    ltac:(pose proof (proj1 (proj1 R));lia) R (entry_spacing k K)
    (first_funded k x y K X Y 0 ltac:(lia)) (initial_route k x y K X Y)
    ltac:(pose proof (regular_span k x y K X Y);lia)).
Qed.
