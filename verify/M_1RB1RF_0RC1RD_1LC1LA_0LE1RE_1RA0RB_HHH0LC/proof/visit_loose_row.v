(* A new row reads the loose row that its parent has sent, and leaves the rows with its register. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require visit_leave rear_forms.
From L3 Require Import child_enter merge_token row_table row_visit size_regular token_balance visit_step.
Import ListNotations.
Import row_visit pair_start token_balance size_level register_state merge_token row_table visit_slot visit_leave sweep_tape row_gaps.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition dbHeight P p := endHeight (PEof P) p.
Definition spacing P p := 11<=p /\ p+5<=PEof P<=2*p.
Local Open Scope Z_scope.
(* A loose row whose gap is too short for the register that reads it. *)
Definition short_gap P u :=
 p4 P<=u-tollL P /\ 2*(u-tollL P)<=p4 (PEof P).
Local Open Scope nat_scope.
Definition fresh y : list lev := [([N.of_nat (y-2)],None,None)].
(* The first contact of a row: a register whose first price is also its last merges with the loose row that the parent has sent,
   and stops in the gap behind it. *)
Theorem loose_exit P x v :
 RegA P -> visit_landing.Lands P x -> (4*x<=p4 P)%Z -> short_gap P v ->
 exits P x [loose P v] (looseStop (PEof P)) (fun y=>fresh (y+2)).
Proof.
 intros R L U [A W] Rt X l c0 C. pose proof (register_size.pow4_lin P) as Big. pose proof (proj1 (proj1 R)) as P0. pose proof (proj1 L) as X0.
 set (g:=Z.to_nat (v-tollL P)). assert (Eg:Z.of_nat g=(v-tollL P)%Z) by (unfold g;lia).
 unfold loose in C. cbn [tapeZ tapeA] in C. rewrite Z_N_nat in C.
 destruct (merge_full.merges_at P x X l _ c0 (proj1 R) L ltac:(unfold price_charge_at.callable,price_charge_at.chargeAt;lia) C) as (D & Go & M).
 destruct (merged_holds P x D g (ls l (btoks [X])) Rt R ltac:(clear - X0;lia) U M
   ltac:(pose proof (row_constants.p4_lin P ltac:(lia));unfold PEof;lia) ltac:(lia)) as (c & Run & H).
 exists c,(ls l (btoks [X])). split;[exact (evstep_trans _ _ _ _ Go Run)|split;[exact H|]].
 intros y R'. change (tapeZ P (fresh (y+2)) R') with ([S1]^^6 *> [S0]^^(N.to_nat (N.of_nat (y+2-2))) *> R').
   replace (N.to_nat (N.of_nat (y+2-2))) with y by lia. exact (label_back l X _ (brings_two C)).
Qed.
