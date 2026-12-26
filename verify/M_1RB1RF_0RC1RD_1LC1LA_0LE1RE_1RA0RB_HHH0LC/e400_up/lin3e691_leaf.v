From L3 Require lin3e41_tow lin3e42_fast lin3e521_scale lin3e550_first lin3e560_touch lin3e570_row lin3e572_depth lin3e572_start lin3e582_flow lin3e583_depth lin3e584_plan lin3e584_row lin3e597_cut lin3e598_cash lin3e598_fund lin3e642_pay lin3e686_chain lin3e686_room lin3e687_link lin3e687_row lin3e688_leaf lin3e691_lift.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e521_scale lin3e570_row lin3e583_depth lin3e584_row lin3e584_plan lin3e598_fund lin3e642_pay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
From L3 Require Import lin3e42_fast lin3e686_room lin3e550_first lin3e597_cut lin3e686_chain lin3e572_depth lin3e687_link lin3e687_row.
Local Open Scope nat_scope.
Local Opaque lin3e546_gate.rootLimit lin3e606_gate.LevelInv.
From L3 Require Import lin3e691_lift lin3e582_flow lin3e560_touch lin3e572_start lin3e598_cash lin3e688_leaf.
Local Open Scope nat_scope.
Lemma drive_leaf d r n p I v :
 RegA (dP d) -> spacing (dP d) p -> rowFund d r 0 ->
 0<n -> routeFrom (rowDataOf d r n p) I v ->
 pendingDrive (rowDataOf d r n p) v 0 p (dbHeight (dP d) p).
Proof.
 intros R S0 F H [N _].
 split;[exact H|].
 exists (singleton (dP d) v),(paidContact (dP d) p r v).
 split;[repeat split;reflexivity|].
 exact (include_action _ _ _ _ _ _ _ _ (proj2 (narrow_contact d p r v R S0 F N))).
Qed.
Theorem drive_row k x y z I v :
 7<=k -> firstPrice k x -> thirdLimit k x y -> z+6<=k ->
 routeFrom (fundedPlan k y z) I v ->
 pendingDrive (fundedPlan k y z) v 0 (altitude k z) (dbAt k z).
Proof.
 intros K X Y L V.
 assert (R:RegA (dP (profile k z))) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 apply (drive_leaf (profile k z) (amount k z) (rowCap k y z) (altitude k z) I v R
    (proj1 (reserve_space k z K ltac:(lia)))).
 - destruct (Nat.eq_dec z 0) as [->|Z0].
   + exact (first_funded k x y K X Y 0 ltac:(lia)).
   + set (a:=k-6-z).
     destruct (full_link k z a _ K ltac:(lia) ltac:(unfold a;lia)
        (ready_all k z a K ltac:(lia) ltac:(unfold a;lia)) (le_n _))
       as (_ & _ & _ & _ & _ & _ & F & _). exact F.
 - destruct z;unfold rowCap.
   + pose proof (regular_span k x y K X Y). lia.
   + pose proof (left_enough (k-6-S z)). lia.
 - exact V.
Qed.
