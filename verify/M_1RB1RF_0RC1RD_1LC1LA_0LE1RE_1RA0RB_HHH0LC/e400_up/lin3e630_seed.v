From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e570_slots lin3e41_tow lin3e525_tick lin3e570_row lin3e583_lift lin3e20_zone lin3e42_fast lin3e570_lift lin3e582_flow lin3e583_pass.
Import ListNotations.
From L3 Require Import lin3e630_band lin3e630_odd lin3e626_kind lin3e572_start lin3e572_nine lin3e572_short lin3e536_flow lin3e536_block lin3e306_gap lin3e582_route lin3e213_train.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowIn rowPrice feeAt sentAt keptAt.
Definition fourFund d r h :=
 (forall i,h<=i<h+4 -> rowFund d r i) /\
 route (dP d) (rowPrice d r (h+3)) (feeAt d r h).
Lemma payment_gate d r h v p :
 let P:=dP d in let q:=S (Pnx P) in
 RegA P -> 20<=p -> p+6<=q -> payBand p q v -> fourFund d r h ->
 routeGate d r h (N.of_nat v) /\ narrowSeed (Pnx P) (sentAt d r h (N.of_nat v)).
Proof.
 intros P q R L U B [F T].
 destruct (price_cap d r h (F h ltac:(lia))) as [A J].
 destruct (price_cap d r (S h) (F (S h) ltac:(lia))) as [C D].
 destruct (direct_seed P p v _ _ _ _ R L U B A J C D (proj1 T) (proj1 (proj2 T))) as [G N].
 split;[|exact N]. split;[exact F|]. split;[exact T|].
 unfold savedAt in *. pose proof (four_pos q). unfold q,P in *. lia.
Qed.
Theorem paid_block d r h v p z :
 let P:=dP d in let C:=Pnx P in let q:=S C in let u:=sentAt d r h (N.of_nat v) in
 RegA P -> RegA C -> 20<=p -> p+6<=q -> payBand p q v -> fourFund d r h ->
 h mod 2=1 -> emptySlots d r h (N.of_nat v) z [] ->
 exists w, routeActions P (rowIn d r) h 4 false 0 z false 0 w /\
 emptySlots d r (h+4) (keptAt d r h) w (singleton C u) /\
 narrowSeed C u /\ short_gap C u /\ (forall x t, ~Rise C x (singleton C u) t).
Proof.
 intros P C q u R RC L U B F H E.
 destruct (payment_gate d r h v p R L U B F) as [G N].
 destruct (odd_four d r h _ z false 0 [] false 0 _ R H G E
   (include_action _ _ _ _ _ _ _ _ (new_single P 0 u R N))) as (w & M & D).
 exists w. split;[exact M|]. split;[exact D|]. split;[exact N|]. split.
 - change (narrowSeed C u) in N. unfold short_gap,narrowSeed in *. lia.
 - intros x t. exact (no_upper_merge C u x t RC N).
Qed.
