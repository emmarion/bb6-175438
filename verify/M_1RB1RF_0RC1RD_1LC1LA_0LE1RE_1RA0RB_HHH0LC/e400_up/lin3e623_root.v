From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e476_step lin3e546_gate lin3e549_bounds lin3e550_first lin3e558_chain lin3e559_bill lin3e559_entry lin3e560_gap lin3e572_depth lin3e572_frame lin3e572_real lin3e578_head lin3e583_frame lin3e583_pass lin3e595_calls lin3e595_handoff lin3e602_plan lin3e551_gap lin3e578_gap lin3e614_lift lin3e614_tower lin3e614_save lin3e615_edit lin3e555_age lin3e514_deficit lin3e615_root lin3e623_chain lin3e623_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition resumesThree C g send k h dep P w := forall v,wideCredit P v ->
 resumeAt k (S h) (paidRows v w) /\
 plannedCalls dep C g (send v) (upstairs k) (ageBase k) (S h) (List.tl (paidRows v w)).
Theorem prepare_three C g send k j x h p e dep P0 :
 7<=k -> firstPrice k x -> openingFour k j -> strongPrice (jump_at k) (firstToken k j) ->
 callPlan C g send (secondData k x) (firstSeed k j) h p e dep P0 ->
 rootLimit k (callDate h) /\ plans k j h p e (resumesThree C g send k h dep P0).
Proof.
 intros K X O Y (Lim & t & u & A & V & N & G). change (S h+2*duration dep<=x) in Lim.
 assert (L:h<x) by lia.
 destruct (regular_prefix k j K O (proj1 Y)) as (a & T & E).
 pose proof (proj2 (call_span _ _ _ _ _ _ O T)) as P.
 pose proof (from_schedule k 0 j _ _ _ ltac:(lia) P) as B.
 pose proof (route_second_path _ _ _ _ _ _ _ A) as Upper.
 rewrite <-E in Upper.
 destruct (regular_calls k 0 h x _ _ _ _ _ _ K X ltac:(lia) B Upper) as (z & D & J & Eq).
 rewrite Nat.add_0_l in J.
 cbv beta iota zeta delta [desc base secondData] in V,G.
 rewrite input_second,size_second in G.
 rewrite input_second,size_second,<-Eq in V.
 pose proof (lin3e595_calls.regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as R.
 destruct (regular_accept _ _ _ _ _ _ _ _ K J R V) as (w & Step & Stock & W & Shape & Sent).
 split;[exact R|]. exists z,w. split.
 2:{ split;[exact Step|]. intros v Credit.
    assert (Rest:resumeAt k (S h) w).
    { replace (S (callDate h)) with (launch (S h)) in Shape by (unfold callDate,launch;lia).
      split;[exact Shape|]. split;[exact Stock|exact (gap_call k h z w ltac:(lia) J Sent)]. }
    destruct (resume_paid _ _ _ v Rest ltac:(rewrite W;exact N)) as (F & Y0).
    split;[exact F|]. rewrite Y0,W. exact (G v Credit). }
 replace (callDate h) with (callDate 0+4*h) by (unfold callDate;lia).
 exact (route_join _ _ 0 (callDate 0) (4*h) _ _ _ _ _ _ _ _ _ (prefix_actions _ _ _ _ _ _ _ _ _ P) D).
Qed.
