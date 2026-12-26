From L3 Require lin3e550_first lin3e565_seed lin3e565_tail lin3e566_core lin3e568_lead lin3e573_land lin3e583_block lin3e583_depth lin3e584_plan lin3e584_row lin3e588_cost lin3e588_part lin3e588_step lin3e589_count lin3e591_child lin3e593_free lin3e597_cut lin3e642_pay lin3e685_cost lin3e686_chain lin3e686_pay lin3e686_room.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e565_seed lin3e565_tail lin3e566_core lin3e573_land lin3e583_depth lin3e583_block lin3e584_row lin3e584_plan lin3e588_cost lin3e588_step lin3e642_pay lin3e685_cost.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
From L3 Require Import lin3e686_room lin3e550_first lin3e597_cut lin3e686_pay lin3e568_lead lin3e588_part lin3e589_count lin3e591_child lin3e593_free lin3e686_chain.
Local Open Scope nat_scope.
Lemma full_link k z a I :
 7<=k -> 1<=z -> z+a+6=k -> ready k z ->
 altitude k (S z)+3<=I ->
 routeLink I (rowAt k z (visits_left a)) (rowAt k (S z) (thirdLength (visits_left a))).
Proof.
 intros K L E C B. pose proof (left_enough a) as N.
 destruct (le_dec 60 k) as [H|H].
 - destruct (first_price k ltac:(lia)) as (x & X & _).
   destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
   pose proof (strict_limit k x y ltac:(lia) X Y ltac:(pose proof (far_price k x H X);lia)) as R.
   assert (A:billFor k I z (visits_left a)).
   { split;[lia|]. split;[exact B|]. exact (price_safe k z a _ K E (le_n _)). }
   pose proof (independent_tests k (Nat.iter z thirdDate (visits_left a)) z) as T.
   rewrite lift_count in T.
   apply (covered_link k I z (visits_left a) H ltac:(lia) C A).
   apply part_blocks;[lia|]. exact (cert_part k x y I z _ H X R C A (T ltac:(lia))).
 - pose proof (paid_small k z a ltac:(lia) L E C) as F.
   destruct (reserve_space k z K ltac:(lia)) as [P M].
   pose proof (proj1 (proj2 (positive_row k z K ltac:(lia)))) as R.
   pose proof (F 1 ltac:(lia)) as [Y U].
   pose proof (proj1 (third_tail (visits_left a) ltac:(lia))) as G.
   split;[exact (profile_next k z)|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact R|]. split;[exact P|]. split;[exact M|].
   split;[exact (proj1 (F 0 ltac:(lia)) 0 ltac:(lia))|].
   split.
   + split;[intros h A;apply Y;lia|]. split;[exact U|].
     exact (proj2 (row_hit _ _ 1 R (proj1 (proj1 C)) (fun h A=>Y h ltac:(lia)))).
   + split.
     * change (forall l,l<=thirdLength (visits_left a) -> routePaid (profile k z) (amount k z) l).
       intros l W. apply (F (localDate l)). unfold thirdDate in G. unfold localDate. lia.
     * exact (conj G B).
Qed.
Lemma ready_all k z a : 7<=k -> 1<=z -> z+a+6=k -> ready k z.
Proof.
 intros K L. revert a. induction L as [|z L IH];intros a E.
 - apply (first_ready k a);lia.
 - pose proof (IH (S a) ltac:(lia)) as R.
   pose proof (full_link k z (S a) _ K L ltac:(lia) R (le_n _)) as B.
   rewrite shrink_left in B.
   exact (advance_ready k _ z _ _ R B ltac:(pose proof (left_enough a);lia)).
Qed.
