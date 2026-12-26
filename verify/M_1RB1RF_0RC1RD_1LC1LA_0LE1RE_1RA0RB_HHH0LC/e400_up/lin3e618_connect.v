From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e476_step lin3e573_guard lin3e597_height lin3e605_dispatch lin3e606_gate lin3e608_fold lin3e608_transfer lin3e617_actual lin3e617_front lin3e618_gap lin3e618_range lin3e618_stamp lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e476_step lin3e597_height lin3e605_dispatch lin3e606_gate lin3e93_sweep lin3e608_transfer lin3e608_fold lin3e617_actual lin3e617_front.
Import ListNotations.
From L3 Require Import lin3e618_gap lin3e618_range lin3e618_stamp lin3e573_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque contactHeight lin3e584_plan.altitude nextHeight inRange entryGap sweepDigit LevelInv active.
Lemma enough_reserve m bare q total I :
 fitsExcursion m bare q total I -> nextHeight (level m)+3<=reserve_at bare q.
Proof.
 intros (H & _). pose proof (proj1 (first_cost (level m))). lia.
Qed.
Theorem fold_active m bare q total I src :
 let rho:=sweepDigit bare (total mod 4) (bres I) in
 3<=m -> c0 -[tm]->+ src -> foldGate m bare q total I src ->
 fitsExcursion m bare q total I ->
 exists gd dst last,src -[tm]->+ dst /\ Z.of_nat gd=entryGap m bare q total I /\
   LevelInv m bare q gd rho dst /\ inRange (level m) bare q gd /\
   dst -[tm]->+ last /\ active m bare q rho last.
Proof.
 intros rho M B F H.
 destruct (exact_fields _ _ _ _ _ _ M B F (enough_reserve _ _ _ _ _ H))
   as (gd & dst & P & E & A).
 pose proof (proj2 (sweep_test _ _ _ _ _ _ E) H) as G.
 destruct (active_entry _ _ _ _ _ _ A G) as (last & V & W).
 exists gd,dst,last. exact (conj P (conj E (conj A (conj G (conj V W))))).
Qed.
