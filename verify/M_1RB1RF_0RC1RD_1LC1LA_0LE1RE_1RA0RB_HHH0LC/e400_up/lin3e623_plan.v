From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e476_step lin3e546_gate lin3e584_plan lin3e596_reserve lin3e597_cut lin3e597_height lin3e601_four lin3e599_stop lin3e602_seed lin3e615_root lin3e38_lvl lin3e599_pending lin3e578_four lin3e572_real lin3e623_lift lin3e623_root lin3e623_top lin3e622_guard lin3e584_row lin3e41_tow.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition continuation k :=
 resumesThree (dP (profile k 1)) (newClock k) (firstSend k) k askDate 2 (PL k 4).
Theorem three_plan n bare u f j c :
 let k:=level n in let i:=reserve_at bare u in
 7<=k -> measuredSeed n bare u f j c -> contactHeight k+3<=i ->
 rootLimit k requestDate /\
 plans k j askDate (contactHeight k) (altitude k 1) (continuation k).
Proof.
 intros k i K A C. destruct (reserve_prices k) as (M & N).
 pose proof (proj1 (first_cost k)).
 destruct (seed_origin n bare u f j c K ltac:(fold k i;lia) A) as (O & Y0 & x & X & D).
 fold k i in X,D.
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (first_links k x y i K X Y ltac:(lia)) as F.
 destruct (call_lift (dP (profile k 1)) (newClock k) (firstSend k) i (secondData k x) (thirdData k x) _ (F 0 ltac:(lia)) D)
   as (s & U & L).
 destruct (call_lift (dP (profile k 1)) (newClock k) (firstSend k) i (thirdData k x) (fourthData k y) _ (F 1 ltac:(lia)) U)
   as (v & R & G).
 pose proof (top_three k x y i v K X Y R) as Z0.
 exact (prepare_three (dP (profile k 1)) (newClock k) (firstSend k) k j x askDate _ _ _ _ K X O Y0 (L _ _ _ _ _ (G _ _ _ _ _ Z0))).
Qed.
