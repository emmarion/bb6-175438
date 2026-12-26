From L3 Require lin3e136_gap lin3e197_guard lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e35_kap lin3e476_step lin3e514_deficit lin3e565_seed lin3e597_height lin3e91_chain lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e197_guard.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e476_step lin3e597_height lin3e93_sweep lin3e91_chain lin3e213_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 minGap thrD.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e136_gap lin3e213_train lin3e216_room lin3e223_place lin3e514_deficit lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque contactHeight lin3e584_plan.altitude lin3e573_guard.nextHeight P0K.
Lemma contact_floor m bare q :
 contactHeight (level m)+3<=reserve_at bare q -> S (P0K (level m))<=q.
Proof.
 intro H. pose proof (proj1 (first_cost (level m))) as E.
 unfold thirdSize,upstairs,upperP,Pnx,PK in E. unfold reserve_at in H. lia.
Qed.
Lemma small_offset m q :
 S (P0K (level m))<=q -> (minGap m-thrD m<=p4 (S q))%Z.
Proof.
 intro H. pose proof (proj2 (range0 m)) as B. pose proof (threshold_positive m).
 pose proof (p4_Lp (P0K (level m))) as A.
 pose proof (compare_p4 (S (S (P0K (level m)))) (S q) ltac:(lia)) as U.
 rewrite fourS in U. fold (level m) in B. lia.
Qed.
