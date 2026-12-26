From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e255_depth lin3e257_measured lin3e259_block lin3e263_age lin3e268_profile lin3e281_clear lin3e283_live lin3e283_request lin3e284_shelf lin3e287_level lin3e289_level lin3e292_choose lin3e293_depth lin3e293_walk lin3e294_result lin3e295_block lin3e295_lift lin3e296_ready lin3e298_next lin3e41_fin lin3e41_tow lin3e93_sweep lin3r_rules.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e41_tow lin3e41_fin lin3e255_depth lin3e259_block lin3e268_profile lin3e257_measured lin3e263_age lin3e137_cnt lin3e20_zone lin3e281_clear lin3e292_choose lin3e293_walk lin3e293_depth lin3e289_level lin3e283_live lin3e283_request lin3e287_level lin3e284_shelf lin3e294_result lin3e295_lift lin3e295_block lin3e296_ready lin3e298_next lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Definition ReturnBlock depth := forall m n irr l Rt v x u y a j w A b Q top c look i span,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 let answer:=lin3e294_result.finish (D (S m)) tokenIn z span in
 3<=depth -> i<turns depth -> ready_at m n irr l Rt v x u y a j w A b Q top c look i span ->
 2*pairsAt A (Q+i+1)=2*pairsAt A Q+8*(i+1) /\ 8*(i+1)<=2^depth /\
 exists R dst, afterWord (fst answer) (sizeAt (fst answer) q span)=den R 0inf /\
 (2<=snd answer)%N /\ (p4 (span+q)<=Z.of_N (snd answer-2))%Z /\
 c -[tm]->+ dst /\
 DatedInv n N l R (shelf d f p m) A (delayed A b m 1) (Q+i+1) (empty_top z (snd answer)) dst /\
 exception ka v x u y a j w A b m (empty_top z (snd answer)) span.
Definition DepthInv depth := DirectDepthInv depth /\ ReturnBlock depth.
Local Opaque DatedInv empty_top lin3e264_step.compactInv higher exception lin3e294_result.finish cntA.
Theorem returns_all depth : ReturnBlock depth.
Proof.
 intros m n irr l Rt v x u y a j w A b Q top c look i span.
 intros ka N d f p D mode r q z tokenIn answer K I0
   (C & Date & Sync & U & B & L & W & V & J & Room & High & Pay & Last & Sep & H & Tail).
 destruct (entry_block depth m n irr l Rt v x u y a j w A b Q top c look i span
   C Date Sync U K I0 B L W V J Room High Pay Last Sep H Tail)
   as (N1 & N2 & R & dst & Right & Amount & Band & Run & End).
 split;[exact N1|]. split;[exact N2|]. exists R,dst.
 split;[exact Right|]. split;[exact Amount|]. split;[exact Band|]. split;[exact Run|].
 split;[exact End|]. rewrite Date in End,J.
 exact (next_exception n irr l R v x u y a j w A b m z tokenIn span dst Pay Last Sep J End).
Qed.
Theorem depth_successor depth :
 3<=depth -> DepthInv depth -> DepthInv (S depth).
Proof.
 intros K [Direct _]. exact (conj (direct_successor depth K Direct) (returns_all _)).
Qed.
Theorem each_depth depth : 3<=depth -> DepthInv depth.
Proof.
 intro K. induction K.
 - exact (conj (direct_induction 3 (le_n _)) (returns_all 3)).
 - apply depth_successor;assumption.
Qed.
