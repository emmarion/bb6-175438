From BusyCoq Require Individual62 TM.
From L3 Require lin3e472_room lin3e605_dispatch lin3e606_gate lin3e608_fold lin3e608_transfer lin3e617_front lin3e618_bound lin3e618_connect lin3e618_gap lin3e618_room lin3e618_train_run lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_dispatch lin3e606_gate lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e608_fold lin3e608_transfer lin3e618_gap.
Local Open Scope nat_scope.
Local Opaque p4 lin3e197_guard.minGap lin3e91_chain.thrD.
Local Open Scope nat_scope.
Local Opaque lin3e597_height.contactHeight lin3e584_plan.altitude lin3e573_guard.nextHeight lin3e35_kap.P0K.
From L3 Require Import lin3e472_room lin3e618_room lin3e618_connect lin3e617_front.
Local Open Scope nat_scope.
Local Opaque lin3e476_step.jump_at.
From L3 Require Import lin3e618_bound.
Local Open Scope nat_scope.
Theorem from_train :
 exists total I src gd dst last,
 let rho:=sweepDigit true (total mod 4) (bres I) in
 c0 -[tm]->+ src /\ foldGate 3 true finalQ total I src /\
 src -[tm]->+ dst /\ Z.of_nat gd=entryGap 3 true finalQ total I /\
 LevelInv 3 true finalQ gd rho dst /\ inRange 7 true finalQ gd /\
 dst -[tm]->+ last /\ active 3 true finalQ rho last.
Proof.
 destruct lin3e618_train_run.train_fold as (total & I & src & C & Run & Gate).
 destruct (fold_active _ _ _ _ _ _ (le_n 3) Run Gate
   (length_suffices _ _ _ _ _ _ Gate (train_length _ C))) as (gd & dst & last & U).
 exists total,I,src,gd,dst,last. exact (conj Run (conj Gate U)).
Qed.
