From L3 Require lin3e41_tow lin3e42_fast lin3e537_cross lin3e550_first lin3e565_seed lin3e565_tail lin3e566_weight lin3e570_ready lin3e570_row lin3e570_slots lin3e572_step lin3e583_block lin3e583_depth lin3e583_four lin3e584_plan lin3e584_row lin3e597_cut lin3e623_lift lin3e623_top lin3e641_early lin3e642_pay lin3e686_chain lin3e686_room lin3e687_link lin3e687_row.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_row lin3e583_depth lin3e583_four lin3e583_block lin3e584_row lin3e584_plan lin3e642_pay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
From L3 Require Import lin3e42_fast lin3e686_room lin3e550_first lin3e597_cut lin3e641_early lin3e686_chain lin3e687_link lin3e572_step lin3e537_cross lin3e687_row lin3e570_ready lin3e566_weight lin3e623_top lin3e623_lift lin3e570_slots.
Local Open Scope nat_scope.
Definition rowClock k z := childClock (profile k z) (amount k z).
Definition sendAt k z y := sentAt (profile k z) (amount k z) 5 (N.of_nat y).
Definition rowCap k y z := match z with 0=>thirdLength y | S _=>visits_left (k-6-z) end.
Lemma child_admts k z : 7<=k -> z+7<=k ->
 loneAdmission (profile k (S z)) (rowClock k z 0).
Proof.
 intros K L. set (a:=k-7-z).
 assert (A:rowClock k z=rowIn (profile k (S z)) (amount k (S z))).
 { destruct (profile_next k z) as (_ & D & E).
   unfold rowClock,rowIn,childClock,childTerm. rewrite D,E.
   change (amount k (S z)) with (nextBase (profile k z) (amount k z)).
   reflexivity. }
 rewrite A. change (loneAdmission (profile k (S z)) (amount k (S z))).
 destruct (full_link k (S z) a _ K ltac:(lia) ltac:(unfold a;lia)
   (ready_all k (S z) a K ltac:(lia) ltac:(unfold a;lia)) (le_n _))
   as (_ & _ & _ & _ & _ & _ & F & _). exact F.
Qed.
Lemma caller_data k x y z :
 let d:=profile k z in let r:=amount k z in
 7<=k -> firstPrice k x -> thirdLimit k x y -> z+7<=k ->
 21<=rowCap k y z /\ rowFund d r 0 /\ initialBill d r /\ (forall i,i<=3 -> routePaid d r i).
Proof.
 intros d r K X Y L.
 set (a:=k-7-z).
 pose proof (left_enough a) as H.
 assert (U:21<=visits_left (S a)) by (rewrite last_age;unfold thirdDate;lia).
 assert (B:21<=rowCap k y z).
 { unfold rowCap. destruct z.
   - exact (Nat.le_trans _ _ _ U (proj2 (third_room k a x y ltac:(unfold a;lia) X Y))).
   - replace (k-6-S z) with (S a) by (unfold a;lia). exact U. }
 split;[exact B|].
 assert (R:routeLink (altitude k (S z)+3) (fundedPlan k y z) (fundedPlan k y (S z))).
 { exact (funded_links k _ x y (S z) K X Y ltac:(lia) (le_n _) z (Nat.lt_succ_diag_r _)). }
 destruct R as (_ & _ & _ & _ & _ & _ & F & I & G & _).
 split;[exact F|]. split;[exact I|]. intros i W. apply G.
 change (i<=visits_left (k-6-S z)). replace (k-6-S z) with a by (unfold a;lia). lia.
Qed.
Theorem depth_leaf k x y z I v :
 let d:=profile k z in let f:=profile k (S z) in
 7<=k -> firstPrice k x -> thirdLimit k x y -> z+7<=k ->
 routeFrom (fundedPlan k y z) I v ->
 callPlan (dP f) (rowClock k z) (sendAt k z) (fundedPlan k y z) v 4
   (dbAt k z) (altitude k (S z)) 0 (dP d).
Proof.
 intros d f K X Y L V.
 destruct (caller_data k x y z K X Y L) as (H & A & F & B).
 assert (R:RegA (dP d)) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 exact (calls_leaf f d (amount k z) (rowCap k y z) (altitude k z) I v
    ltac:(pose proof (proj1 (proj1 R));lia) R (proj1 (reserve_space k z K ltac:(lia)))
    A F B (proj1 (profile_next k z)) (regA_PL k (S (S (rowIndex (S z)))) ltac:(lia))
    (child_admts k z K L) H V).
Qed.
