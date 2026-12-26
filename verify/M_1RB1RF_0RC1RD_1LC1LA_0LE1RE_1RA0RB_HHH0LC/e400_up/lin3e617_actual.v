From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e605_dispatch lin3e606_gate.
Import ListNotations.
From L3 Require Import lin3e617_front lin3e617_entry.
Local Open Scope nat_scope.
Theorem active_entry n bare q gd rho src :
 LevelInv n bare q gd rho src -> inRange (level n) bare q gd ->
 exists dst,src -[tm]->+ dst /\ active n bare q rho dst.
Proof.
 intros A G. destruct (paid_entry _ _ _ _ _ _ A G) as (dst & P & T).
 exists dst. exact (conj P (merge_active _ _ _ _ _ T)).
Qed.
