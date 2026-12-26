From L3 Require lin3e221_loop lin3e41_tow lin3e476_step lin3e546_gate lin3e550_first lin3e573_guard lin3e578_four lin3e584_plan lin3e584_row lin3e584_space lin3e596_reserve lin3e597_cut lin3e599_lift lin3e602_seed lin3e614_tower lin3e615_root lin3e623_root lin3e686_chain lin3e687_plan lin3e687_row lin3e688_leaf lin3e688_lift.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e476_step lin3e584_row lin3e584_plan lin3e584_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e550_first lin3e573_guard lin3e597_cut lin3e686_chain lin3e599_lift lin3e687_row lin3e578_four lin3e546_gate lin3e596_reserve lin3e602_seed lin3e614_tower lin3e615_root lin3e623_root lin3e687_plan lin3e688_leaf lin3e688_lift.
Local Open Scope nat_scope.
Local Opaque dbAt rowClock sendAt duration.
Definition localAsk z := Nat.iter (S (S z)) parentDate 4.
Definition resumeDepth k z :=
 resumesThree (dP (profile k (S z))) (rowClock k z) (sendAt k z)
   k (localAsk z) (S (S z)) (dP (profile k z)).
Theorem depth_plan n bare u f j c z :
 let k:=level n in let i:=reserve_at bare u in
 7<=k -> z+7<=k -> measuredSeed n bare u f j c -> dbAt k z+3<=i ->
 exists x,firstPrice k x /\ S (localAsk z)+2*duration (S (S z))<=x /\
 rootLimit k (touchDate z) /\
 plans k j (localAsk z) (dbAt k z) (altitude k (S z)) (resumeDepth k z).
Proof.
 intros k i K L A C. destruct (reserve_prices k) as [M N].
 pose proof (proj1 (touch_prices k z)) as H.
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as G.
 change (nextHeight k<=altitude k z) in G.
 destruct (seed_origin n bare u f j c K ltac:(fold k i;lia) A) as (O & B & x & X & R).
 fold k i in X,R.
 destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (stack_projection (dP (profile k (S z))) (rowClock k z) (sendAt k z) i
   (prependRows k x (fundedPlan k y)) (S (S z)) _
   (combined_links k i x y z K X Y ltac:(lia) ltac:(lia)) R) as (v & V & F).
 pose proof (F 4 _ _ _ _ (depth_leaf k x y z i v K X Y L V)) as P.
 rewrite Nat.add_0_r in P.
 exists x. split;[exact X|]. split;[exact (proj1 P)|].
 exact (prepare_three _ _ _ k j x (localAsk z) _ _ _ _ K X O B P).
Qed.
