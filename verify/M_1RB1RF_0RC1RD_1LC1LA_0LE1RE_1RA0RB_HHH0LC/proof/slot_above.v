(* A price above all strips lets the whole train fall; the slot that this leaves is still read. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require margin_range price_register register_jump register_state row_order row_tenth row_toll size_costs slot_law slot_two_words
 slot_two_read size_row price_charge_at strip_head.
From L3 Require Import margin_law row_visit slot_clear slot_unit stop_opening visit_step.
Import row_visit margin_range visit_step register_state register_jump.
Local Open Scope nat_scope.
Local Opaque BQ price_register.tollL LpN.
Local Notation AP := price_register.AP.
Import slot_two_words.
(* The gap in front of a train pays for a landing from 8.67 X on. *)
Lemma six_pays P y : size_costs.RegSz P -> (867*p4 P<=100*y)%Z -> (18+4*(price_register.tollL P-y)<=Z.of_N (sixGap P))%Z.
Proof.
 intros Rg Y. pose proof (row_tenth.toll_form P Rg). pose proof (slot_unit.six_val P). pose proof (register_size.L_A P). pose proof (size_costs.A_big P Rg). lia.
Qed.
(* The gap that a row leaves pays for it from AP on. *)
Lemma gap_fits P y G b : size_costs.RegSz P -> (AP P<y)%Z -> slot_law.slotOK P (G,None,b) -> (18+4*(price_register.tollL P-y)<=Z.of_N G)%Z.
Proof.
 intros Rg Price (L & _). pose proof (row_tenth.toll_form P Rg). pose proof (row_tenth.ap_form P Rg). pose proof (size_costs.A_big P Rg). pose proof (slot_law.unit_low P b). lia.
Qed.
(* A register that cannot pay the toll dies in the first gap of the slot. What it misses is at least one, so the lowest marker of its fall and
   the rest have their six blanks. *)
Theorem lean_visit P y G a b : size_costs.RegSz P -> (0<=y<price_register.tollL P)%Z -> row_order.dropAt P y (row_toll.fall P y) ->
 (18+4*(price_register.tollL P-y)<=Z.of_N G<=64*p4 (Pnx P))%Z -> follows P true (register_residue.rN G) (slotTail P (G,a,b)) -> strip_scan.stops P y (G,a,b).
Proof.
 intros Rg Price Drop Rest Next. pose proof (proj1 Rg) as Big.
 assert (Di:dies P y (Mark G::slotTail P (G,a,b))) by (right;split;[lia|]; split;[exact Drop|]; do 2 eexists; split;[reflexivity|unfold row_order.lean_room;lia]).
 destruct (dead_turn P y _ ltac:(lia) ltac:(lia) Di) as (Turn & Cells & Words).
 exists (sixGap P),(deadOn P y (Mark G::slotTail P (G,a,b))). split;[intro T;destruct a,b;exact (Turn T)|].
 split;[|rewrite Cells;change (cellsOf (Mark G::?l)) with (1+cellsOf l);lia].
 split;[exact (trail_broad.six_bound P (Pnx P) ltac:(unfold Pnx;lia))|]. split;[|rewrite Words;destruct a,b;cbn;lia].
 rewrite (margin_range.six_res P:register_residue.rN (sixGap P)=2). intros P0 w Sz.
 apply dead_leads;[unfold Pnx in Sz;lia|exact Di|intro;lia|]. intros H l E _. injection E as <- <-. destruct Drop as (KP & Dk & _). change (2<=row_toll.fall P y<P) in KP. set (K:=row_toll.fall P y) in *.
 pose proof (register_size.compare_p4 _ _ Sz) as Ps. split;[lia|].
 split;[apply (ranged_up (Pnx P) _ _ (size_next _ _ _ _ Sz));unfold ranged,price_register.leanGap;rewrite Z2N.id;lia|].
 unfold price_register.leanGap. rewrite (margin_law.gap_res G (price_register.tollL P-y) ltac:(clear - Rest;lia)). exact (Next P0 _ (size_next _ _ _ _ Sz)).
Qed.
(* What a slot has to hold for the visit of a price y below the toll. A bare gap has the room for the landing. A fee is wide, or it is the train cost of
   two prices x1, x2 with the same last digits. The slots of a row and the slots of the root are both of this form. *)
Definition slotShape P f y x1 x2 (v:visit_slot.slot) := let '(G,a,b):=v in ranged (Pnx P) (endGap v) /\ oldAt P (register_residue.rN (endGap v)) b /\
 match a with None=>(y<price_register.tollL P -> AP P<y /\ 18+4*(price_register.tollL P-y)<=Z.of_N G)%Z
 | Some g=>G=sixGap P /\ slot_two_read.slotFee P x1 x2 g b /\ (b<>None -> slot_two_read.sameDigits P f x1 x2) end.
(* Such a slot can be read as it stands. *)
Lemma shape_fits P f y x1 x2 v : 128<=P -> slotShape P f y x1 x2 v -> slotFits P (fst (fst v)) (slotTail P v).
Proof.
 intros Big Shape. destruct v as [[G a] b]. destruct Shape as (Gap & Old & Form).
 destruct (slot_follows P false G a b Big ltac:(destruct a;[intros _;exact (proj1 Form)|contradiction]) Gap Old) as (Rn & Next).
 exact (conj Rn (conj Next (proj1 (proj2 (tail_cells P (G,a,b)))))).
Qed.
(* The visit of a slot by a price below the toll, for the rows and for the root. Up to 8.67 X it falls through the gap of a fee into the train.
   From there on, and in a bare gap always, the register dies in the first gap. *)
Theorem unpaid_slot P f y x1 x2 v : size_row.size_row.RegA P -> slot_clear_numbers.adicAt P f y -> (y mod 2=1)%Z -> (y<price_register.tollL P)%Z ->
 (352*p4 P<15*price_charge_at.chargeAt P y)%Z -> slotShape P f y x1 x2 v -> strip_scan.stops P y v.
Proof.
 intros RA Ad Odd Top Lo Shape. destruct v as [[G a] b]. destruct Shape as (Gap & Old & Form). pose proof (proj1 RA) as Rg. pose proof (proj1 Rg) as Big.
 pose proof (row_tenth.ap_form P Rg) as Af. pose proof (size_costs.A_big P Rg) as Ab. pose proof (register_size.four_pos P) as X0.
 assert (Six:a<>None -> G=sixGap P) by (destruct a;[intros _;exact (proj1 Form)|contradiction]).
 assert (Lean:(AP P<y)%Z -> (18+4*(price_register.tollL P-y)<=Z.of_N G)%Z -> strip_scan.stops P y (G,a,b)).
 { intros Over Room. destruct (slot_follows P true G a b ltac:(lia) Six Gap Old) as (Rn & Next).
   exact (lean_visit P y G a b Rg ltac:(lia) (slot_clear_numbers.adic_drop P f y Ad Rg Odd (conj Over Top)) (conj Room (proj2 Rn)) Next). }
 destruct a as [g|];[|destruct (Form Top) as (Over & Room);exact (Lean Over Room)]. destruct Form as (-> & Fee & Same).
 destruct (Z_lt_ge_dec (100*y) (867*p4 P)) as [B|B];[|exact (Lean ltac:(lia) (six_pays P y Rg ltac:(lia)))].
 exact (slot_two_read.unpaid_visit P f y g b x1 x2 RA Ad Odd Lo ltac:(lia) Fee (proj1 Gap) Old Same).
Qed.
