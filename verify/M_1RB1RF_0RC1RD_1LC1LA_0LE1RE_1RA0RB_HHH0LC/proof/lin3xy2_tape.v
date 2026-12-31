From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e235_to_x75_room e270_to_e615_leaf e318_to_i23_rows e39_to_w48_pow e556_to_i44_tape
 e724_to_xv5_poly.
(* The turn of a row at its date, the arrival at that date, and the walk of
   a whole stack of rows. *)
From Coq Require Import List Arith ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3e20_zone lin3b2_rle lin3e41_tow lin3e565_seed lin3e570_row lin3i36_visit lin3e636_base lin3e636_ports.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation tapeMap := (list run -> list run).
(* The turn at the date u with the slot v, on the suffix T. *)
Definition turnsOn (d:ldat) (r:Z) (u:nat) v T B : Prop :=
 lin3e675_drop.rowTurn (dP d) (rowIn d r u) (lin3e594_prefix.saved d r u (u/2)) (lin3e729_slots.slotRuns (dP d) v T) B.
(* Arrival is the same for all deadlines at or after the cut. *)
Lemma arrive d r h u m A R t c : u<=thirdDate h+3 -> thirdDate h<=u<=m ->
 (forall x,thirdDate h<=x<u -> rowFund d r x) ->
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h t c ->
 exists z c1,c -[tm]->* c1 /\ A (runsZ (Pnx (dP d)) t R) u z c1 /\ lin3e729_caller.returnedRow d r u z [].
Proof.
 intros Hq Hu Fu [Fl Walk] O. set (X:=runsZ (Pnx (dP d)) t R).
 destruct (flexible_over A d r Fl R h t c X [] O eq_refl) as (z & (P & E & T) & St).
 destruct (lin3e729_caller.last_quiet A d r u (thirdDate h) X z c
   (flat_of_walking _ _ _ _ _ (proj2 Hu) Walk) ltac:(lia) Fu P ltac:(rewrite E;reflexivity) St)
   as (dst & w & Run & End & Pw & View & Tail).
 assert (U:lin3e565_tail.thirdLength u=h).
 { replace u with (thirdDate h+(u-thirdDate h)) by lia. apply lin3i09_fee.third_len. lia. }
 rewrite E in View. exists w,dst. split;[exact Run|]. split;[exact End|].
 split;[exact Pw|]. split;[unfold lin3e729_caller.returnFields;rewrite U;exact View|exact (eq_trans Tail T)].
Qed.

(* What a stack of rows does from the tenth visit of its top row on.
   A stands for everything below the stack: A R j z c says that in the
   machine c the row next to it has had j visits and holds z, with the tape R
   behind. l puts the rows of the stack on top of A, each at the date of
   a call (lin3h53_stack.layersAt). At the end the lowest row of the stack has
   had its m visits, and the stack with the tape W of its top row is B.
   A nonempty interval from its stop u to its deadline m makes progress. *)
Definition rowsPassM P g (l:visitState->visitState) W u m (B:tapeMap) : Prop :=
 forall A R t c, visitsV P g m A -> l A R 10 t c ->
 exists dst,c -[tm]->* dst /\ A (B (runsZ W t R)) m [] dst /\ (u<m -> c -[tm]->+ dst).
