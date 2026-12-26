From BusyCoq Require Individual62 TM.
From L3 Require lin3e34_tr lin3e41_tow lin3e570_row lin3e627_cost lin3e627_scan lin3e632_row lin3e91_chain lin3i14_e636_ports lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3i14_e636_ports lin3e34_tr lin3e627_cost lin3e627_scan lin3e632_row.
Local Open Scope nat_scope.
Theorem visit_cutoff n D Q A m d r u G a b t R c :
 let z:=lvOf (dP d) (rowList d r u,G,a,b)::t in
 visits n (S D) Q (dP d) (rowIn d r) m A ->
 S u<=m -> A R u z c -> failsPrice d r u -> landsUntil d r u ->
 exists! j,firstLoss d r u j /\
   exists dst,c -[tm]->+ dst /\ exactRow n (Fb1R (S n)) (Q u) (S D) d r u j G a b t R dst.
Proof.
 intros z (_ & _ & _ & Enter) U Start F L.
 destruct (row_loss _ _ _ F L) as (j & J & Only).
 destruct (Enter R u z c U Start) as (mid & w & Run & Free & T).
 destruct (depth_cut n (Fb1R (S n)) (Q u) D d r u j G a b t R w mid T J Free)
   as (hit & Path & Out).
 destruct (full_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ F J Out) as (dst & Move & End).
 exists j. split;[|intros i [I _];exact (Only i I)].
 split;[exact J|]. exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run
   (progress_evstep_trans _ _ _ _ Path Move)) End).
Qed.
