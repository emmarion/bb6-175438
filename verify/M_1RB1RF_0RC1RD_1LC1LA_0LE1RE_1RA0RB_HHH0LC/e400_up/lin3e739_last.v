From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e42_fast lin3e472_room lin3e584_plan lin3e584_row lin3e626_kind lin3e642_clock lin3e729_inner lin3e729_law lin3e729_outer lin3e738_frame lin3e738_fund lin3e739_finish lin3e739_frame lin3e739_loose lin3e739_merge lin3e739_pass lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e42_fast lin3e584_row lin3e584_plan lin3b2_rle lin3e472_room lin3e642_clock lin3e729_outer lin3e729_law lin3e738_frame lin3e729_inner lin3e738_fund lin3e739_frame lin3e739_loose lin3e739_finish.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e727_object.scanning runsZ profile amount savedP looseSize preservedEdge childExact beforeTwo.
From L3 Require Import lin3e739_pass lin3e739_merge.
Local Open Scope nat_scope.
Local Opaque finalScale atSuffix atRear looseDigit suffix.
Definition firstWidth rho := nextSize (Swept true) finalQ (altitude 7 1) rho.
Definition firstKind rho := nextKind (Swept true) rho.
Definition rearWidth rho digit := nextSize (firstKind rho) (firstWidth rho) (S finalScale) digit.
Definition rearKind rho digit := nextKind (firstKind rho) digit.
Definition rearDigit v := looseDigit (profile 7 1) (amount 7 1) 3 v.
Theorem to_suffix rho w R mid :
 pricedEdge 7 true finalQ rho w R ->
 preservedEdge 7 0 w R -> childExact 7 w -> beforeTwo 3 (baseRear 7 w R) mid ->
 exists dst digit v, digit<4 /\ payBand (firstWidth rho) (S finalScale) v /\
 suffix (rearKind rho digit) (rearWidth rho digit)=den R 0inf /\
 mid -[tm]->+ dst /\ atRear 4 16 (PEof finalScale) atSuffix (rearDigit v) R dst.
Proof.
 intros (digit & v & L & Low & Band & Tail & Ten) Old Ch Start.
 destruct (follow_rows w R mid Old Ch Start) as (x & Step & X).
 destruct (finish_child 4 15 (profile 7 1) (amount 7 1) 3 v (firstWidth rho) looseSize w R x
   (regA_PL 7 5 ltac:(lia)) Low Band (proj1 (fifth_last 7 0 eq_refl)) Ten last_room X) as (dst & Path & End).
 exists dst,digit,v. exact (conj L (conj Band (conj Tail (conj (progress_evstep_trans _ _ _ _ Step Path) End)))).
Qed.
