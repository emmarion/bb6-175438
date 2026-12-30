From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e235_to_x75_room e270_to_e615_leaf e318_to_i23_rows e39_to_w48_pow e415_to_e415_join e556_to_i44_tape
 e724_to_xv5_poly.
(* Once the first turn has placed the slot, a line row acts on the free suffix. *)
From Coq Require Import List Arith ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3e20_zone lin3b2_rle lin3e41_tow lin3e565_seed lin3e570_row lin3e594_prefix lin3e716_rear lin3i36_visit lin3e636_base lin3e636_ports.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation tapeMap := (list run -> list run).
(* The turn consumes the suffix T and leaves a kept rear with slot B.
   Without a carry the slot is built on T itself. *)
Definition turnsOn (d:ldat) (r:Z) (u:nat) T B : Prop := forall z j G a b,
 lin3e729_caller.returnedRow d r u z [] -> lin3e729_caller.returnFields d r u=(j,G,a,b) ->
 lin3e716_turn.slotWalk d r u (u/2) G a b T B.
Definition turnsTo d r u (Z0:tapeMap) := forall T,turnsOn d r u T (Z0 T).
(* Arrival is the same for all deadlines at or after the cut, whether the row pays or carries. *)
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

(* With no carry we can use the tape as it stands. A carry needs one
   additional walk on that tape before the row below can use it. *)
Definition advance (carry:bool) P x (R U:list run) :=
 if carry then lin3e672_lean.walks P x [] R [] U else U=R.
(* At the tenth visit the returned tape is already determined.
   A nonempty interval from the stop to the deadline makes progress. *)
Definition rowsPassM P g (l:visitState->visitState) W u m (B:tapeMap) : Prop :=
 forall A R t c, visitsV P g m A -> l A R 10 t c ->
 exists dst,c -[tm]->* dst /\ A (B (runsZ W t R)) m [] dst /\ (u<m -> c -[tm]->+ dst).
