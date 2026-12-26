From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e42_fast lin3e584_plan lin3e584_row lin3e642_clock lin3e681_map lin3e684_advance lin3e738_fund lin3e739_last lin3e739_merge lin3e741_law lin3e743_room lin3e756_seven lin3e756_seven_run lin3e756_wide lin3e757_child lin3e757_law lin3e757_scale lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e42_fast lin3e584_row lin3e584_plan lin3e642_clock lin3e738_fund.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e727_object.scanning runsZ profile amount savedP looseSize lin3e729_law.preservedEdge lin3e738_frame.childExact lin3e729_inner.beforeTwo.
From L3 Require Import lin3e739_merge.
Local Open Scope nat_scope.
Local Opaque finalScale atSuffix lin3e739_loose.atRear lin3e739_finish.looseDigit lin3e626_kind.suffix.
From L3 Require Import lin3e739_last lin3e756_wide lin3e756_seven lin3e757_child lin3e757_scale lin3e741_law lin3e743_room lin3e681_map lin3e684_advance.
Local Open Scope nat_scope.
Local Opaque lin3e757_scan.cappedScan lin3e757_bound.measuredRear rearWidth rearKind lin3e606_gate.LevelInv afterSweep outGap outDigit lin3e472_room.finalQ.
From L3 Require Import lin3e757_law.
Theorem restore_eight :
 RowsBudget ->
 exists r t u T I dst,sizes8 r t u /\ c0 -[tm]->+ dst /\ afterSweep 4 t u T I dst /\
 Wide 4 t u (outGap 4 t u T I) (outDigit t T I) 1 Inner dst.
Proof.
 intro Budget.
 destruct lin3e756_seven_run.actual_step as (g & r & src & W & _).
 destruct (open_wide _ _ _ _ _ _ _ _ W) as (c & P & A).
 destruct (rows7 g r c A) as (R & U & site & mid & _ & _ & _ & Back & H & w & Eq & B & Old & Ch).
 subst U.
 pose proof (progress_trans _ _ _ _ (proj1 (proj2 (proj1 W)))
   (progress_evstep_trans _ _ _ _ P Back)) as Lead.
 destruct (Budget r w R mid Lead B Old Ch H) as (x & Step & X).
 destruct B as (digit & v & L & Low & Band & Tail & Ten).
 assert (Scale:PEof finalScale+10<=altitude 8 2).
 { change (2*(4*savedP 7+8)+4+10<=altitude 8 2).
   pose proof saved_size. pose proof (proj2 next_prices). lia. }
 destruct (paid_child (altitude 8 2) 4 (profile 7 1) (amount 7 1) 3 v (firstWidth r) looseSize w R x
   (regA_PL 7 5 ltac:(lia)) Low Band (proj1 (fifth_last 7 0 eq_refl)) Ten Scale last_room X)
   as (a & Move & Pay).
 pose proof (progress_trans _ _ _ _ Lead (progress_evstep_trans _ _ _ _ Step Move)) as Visit.
 destruct (paid_suffix r digit v R a L Visit Tail Pay) as (S0 & dst & T & I & M & E & New).
 exists r,(asFrozen r digit),(eightSize r digit),T,I,dst.
 exact (conj S0 (conj (progress_trans _ _ _ _ Visit M) (conj E New))).
Qed.
