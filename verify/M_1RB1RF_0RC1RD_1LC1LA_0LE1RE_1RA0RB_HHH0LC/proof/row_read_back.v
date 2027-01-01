(* A register that comes back reads a row at any date, with its slot, and then the rows below it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require margin_range price_register register_jump register_residue register_state root_last_turn row_after_cut row_ascent row_order row_turns
 size_costs slot_law slot_two_words train_step row_merge turn_half.
From L3 Require Import row_gaps row_table row_visit slot_clear token_balance visit_step.
Import slot_two_words row_order row_visit row_table token_balance visit_step row_after_cut root_last_turn register_state margin_range register_jump
 row_turns visit_bill slot_law.
Local Open Scope Z_scope.
Local Opaque valueAt wideMarker.
(* What a turn of a kept row leaves of the fee: the rest over the toll, and below the toll the gap that the descent leaves. *)
Section Fees.
Import price_register size_costs.
Variables (d:ldat) (r:Z) (f u:nat).
Local Notation P := (dP d).
Local Notation h := (wideMarker d r u).
Local Notation x := (valueAt d r u h).
Local Notation D := (token_balance.tollL P-x).
Hypothesis A:plainRow d r.
Let V := proj1 A.
Let L : RegSz P := proj1 (proj1 (proj1 V)).
Let P4 := proj1 (proj2 A).
Hypothesis U3:(3<=u)%nat.
Lemma lean_gap : AP P<x<token_balance.tollL P ->
 3*D+12<=64*p4 P /\ endBounds P (Z.to_N (Z.of_N (gapAt d r u h)-4*D-12)).
Proof.
 intro H. pose proof (proj1 (usable d r u)) as B.
 pose proof (Nat.Div0.mul_div_le u 2).
 destruct (lean_cost P x _ L H (old_value d r u h V ltac:(lia))) as (Positive & T & G).
 split;[exact T|]. set (z:=valueAt d r (pred u) h) in *.
 assert (E:Z.of_N (gapAt d r u h)-4*D-12=KR P+4-3*z-4*D-12).
 { unfold gapAt. fold z. rewrite Z2N.id by exact Positive. reflexivity. }
 rewrite E. apply end_form.
 - pose proof (train_step.big_price P ltac:(pose proof (proj1 L);lia)). lia.
 - pose proof (plain_digit d r (pred u) h A ltac:(lia)) as Digit. fold z in Digit.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (R:KR P mod 4=0) by (rewrite (KR_R _ L);lia).
   lia.
Qed.
Lemma paid_gap : slot_clear.settled d r f u -> feeBound d r u -> token_balance.tollL P<=x -> endBounds P (Z.to_N (x-token_balance.tollL P)).
Proof.
 intros Cl J T. destruct (usable d r u) as (B & Bd). pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (slot_clear_numbers.toll_gap P f x (Cl u (le_n _)) _ (row_tenth.toll_form P L)) as Gap.
 pose proof (price_register.LpN_ge5 f ltac:(destruct (proj1 (Cl u (le_n _))) as ((_ & F6 & _) & _);lia)).
 apply end_form.
 - destruct (Nat.eq_dec h 0) as [E|Jp].
   { unfold feeBound in J. rewrite E in *. lia. }
   specialize (Bd (h-1)%nat ltac:(lia)).
   pose proof (old_value d r u (h-1) V ltac:(lia)) as O.
   pose proof (row_order.adjacent d r u (h-1) ltac:(lia)) as E.
   replace (S (h-1)) with h in E by lia.
   rewrite (AP_R _ L) in Bd. pose proof (L_A P).
   rewrite (UK_R P L) in *. lia.
 - pose proof (plain_digit d r u h A ltac:(lia)) as E.
   pose proof (Nat.div_mod P 4 ltac:(lia)) as Pq. rewrite P4 in Pq.
   assert (F:token_balance.tollL P mod 4=0) by (rewrite (UK_R P L);lia). lia.
Qed.
End Fees.
Local Open Scope nat_scope.
Local Opaque wideMarker valueAt BQ LpN.
(* One turn of a kept row leaves a list of objects: a block of markers with its train, and the saved markers that it did not touch.
   A register between two objects reads it. A turn takes P+3 cells and one for each saved marker. *)
Section Turn.
Variables (d:ldat) (r:Z) (f:nat).
Local Notation P := (dP d).
Hypothesis Pl:plainRow d r.
(* What one turn leaves: the gap of a whole train, and the register dead in front of the saved markers that it did not read. *)
Definition turnList v z := let h:=wideMarker d r v in Mark (sixGap P)::deadOn P (valueAt d r v h) (marksOf (skipn h (passGaps d r v z))).
Lemma next_gap v z h : h<z -> skipn h (passGaps d r v z)=row_order.gapAt d r v h::skipn (S h) (passGaps d r v z).
Proof.
 intro H. pose proof (row_order.cut_row d r v z (S h) H) as C. rewrite row_order.pass_more,<-app_assoc,(row_order.cut_row d r v z h) in C at 1 by lia. exact (app_inv_head _ _ _ C).
Qed.
(* Below the toll the train lands at a smaller size, by the last digits of the price, and the first of these markers pays. *)
Lemma turn_dies v z : let h:=wideMarker d r v in slot_clear.settled d r f v -> canKeep d r v z -> dies P (valueAt d r v h) (marksOf (skipn h (passGaps d r v z))).
Proof.
 intros h Cl K. pose proof (proj1 Pl) as V. destruct (kept_marker d r v z V K) as (Z & F & Fit). fold h in Z,F,Fit. set (y:=valueAt d r v h) in *.
 destruct (Z.le_gt_cases (tollL P) y) as [C|C];[left;exact C|right].
 pose proof (plain_digit d r v h Pl ltac:(lia)) as Odd. fold y in Odd. split;[exact C|].
 split;[exact (slot_clear_numbers.adic_drop P f y (Cl v (le_n _)) (proj1 (proj1 (proj1 V))) ltac:(lia) (conj F C))|].
 do 2 eexists. split;[rewrite next_gap by lia;reflexivity|].
 destruct (root_last_turn.lean_cost _ _ _ (proj1 (proj1 (proj1 V))) (conj F C) (row_after_cut.old_value d r v h V ltac:(lia))) as (Pos & _ & G & _).
 pose proof (register_size.four_pos P). unfold row_order.lean_room,row_order.gapAt. rewrite Z2N.id by exact Pos. lia.
Qed.
(* The turn itself, on the way up. The markers before the last one it reads cost at most AP each. *)
Theorem turn_walk v z T : let h:=wideMarker d r v in slot_clear.settled d r f v -> canKeep d r v z ->
 row_ascent.turnsTo P (row_turns.rowIn d r v) (trailR (passGaps d r v z) T)
   (trailR (passGaps d r (S v) h) (tapeOf (turnList v z) T)).
Proof.
 intros h Cl K. pose proof (turn_dies v z Cl K) as D. pose proof (proj1 Pl) as V. destruct (kept_marker d r v z V K) as (Z & F & _).
 destruct (row_order.usable d r v) as (Hu & Offer). fold h in Z,F,Hu,Offer,D.
 pose proof (row_prefix.walked_at d r v h Pl ltac:(lia) Offer) as W.
 pose proof (proj1 (proj1 (proj1 (proj1 V)))) as P1. pose proof (proj1 (proj1 (proj2 (row_order.toll_ratio d (proj1 V))))) as A0.
 pose proof (proj1 (dead_turn P (valueAt d r v h) _ ltac:(lia) ltac:(lia) D) T) as Go. rewrite tapeOf_marks in Go.
 rewrite (row_order.cut_row d r v z h),trailR_app by lia. unfold row_turns.rowIn. rewrite <-row_ledger.marker_zero. exact (row_ascent.passes_turn (row_merge.row_passes P _ _ _ ltac:(lia) h 0 W) Go).
Qed.
Lemma turn_cells v z : let h:=wideMarker d r v in slot_clear.settled d r f v -> canKeep d r v z -> pricesFit d r v z ->
 cellsOf (turnList v z)=P+3+(z-h) /\ wordsOf (turnList v z)=0.
Proof.
 intros h Cl K (Len & _). pose proof (turn_dies v z Cl K) as Di. destruct (kept_marker d r v z (proj1 Pl) K) as (Z & F & _). fold h in Z,F,Di.
 pose proof (proj1 (proj1 (proj2 (row_order.toll_ratio d (proj1 (proj1 Pl)))))) as A0.
 destruct (dead_turn P (valueAt d r v h) _ ltac:(pose proof (proj1 (proj1 (proj1 (proj1 (proj1 Pl)))));lia) ltac:(lia) Di) as (_ & C & W0).
 change (1+cellsOf (deadOn P (valueAt d r v h) (marksOf (skipn h (passGaps d r v z))))=P+3+(z-h) /\ wordsOf (deadOn P (valueAt d r v h) (marksOf (skipn h (passGaps d r v z))))=0).
 rewrite C,W0,cellsOf_marks,wordsOf_marks,length_skipn,Len. lia.
Qed.
Hypothesis Big:128<=P.
Theorem turn_good P0 w v z : let h:=wideMarker d r v in P<=regSize P0 w ->
 3<=v -> slot_clear.settled d r f v -> feeBound d r v -> canKeep d r v z -> pricesFit d r v z ->
 good P0 w (turnList v z).
Proof.
 intros h Sz V Cl Fee K (Len & G). pose proof (turn_dies v z Cl K) as Di. destruct (kept_marker d r v z (proj1 Pl) K) as (Z & F & Fit). unfold turnList. fold h in Z,F,Fit,Di|-*. set (y:=valueAt d r v h) in *.
 pose proof (proj1 (proj1 (proj2 (row_order.toll_ratio d (proj1 (proj1 Pl)))))) as A0.
 pose proof (fun x=>row_after_cut.size_up P0 P0 w (w+x) (le_n _) ltac:(lia)) as Up.
 assert (Rest:forall j x g,register_residue.rN g=3 -> leads P0 (w+1+x) (near true (register_residue.rN g)) enters (marksOf (skipn j (passGaps d r v z)))).
 { intros j x g Three st E. rewrite Three in E. refine (marks_good P0 _ _ _ st (near_enters true 3 st (fun _=>eq_refl) E)).
   rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. refine (Forall_impl _ (fun a A=>ranged_up P _ a _ A) (proj2 G)). rewrite <-Nat.add_assoc. exact (Nat.le_trans _ _ _ Sz (Up _)). }
 pose proof (train_step.big_price P Big) as Low. pose proof (register_size.L_A P) as Six.
 assert (In:forall x,P<=regSize P0 (w+1+x)) by (intro x;rewrite <-Nat.add_assoc;exact (Nat.le_trans _ _ _ Sz (Up _))).
 apply mark_leads;[exact enters_valid|exact (ranged_up P _ _ Sz (trail_broad.six_bound P P (le_S _ _ (le_n _))))|]. rewrite (margin_range.six_res P:register_residue.rN (sixGap P)=2).
 apply dead_leads;[pose proof (Up 1);lia|exact Di| |].
 - intro Cost. destruct (paid_gap d r f v Pl V Cl Fee Cost) as (E1 & E2). exact (conj (ranged_up P _ _ (In _) E1) (Rest _ _ _ E2)).
 - intros H l E Cost. destruct Di as [Bad|(_ & Dr & _)];[lia|]. rewrite next_gap in E by lia. injection E as <- <-.
   destruct (lean_gap d r v Pl V (conj F Cost)) as [Mid (E1 & E2)]. fold h y in Mid,E1,E2.
   pose proof (register_size.compare_p4 _ _ (In 0)) as P0w. rewrite Nat.add_0_r in P0w. split;[lia|exact (conj (ranged_up P _ _ (In _) E1) (Rest (S h) _ _ E2))].
Qed.
End Turn.
Local Transparent wideMarker valueAt BQ LpN.
Local Opaque wideMarker.
(* The state of a row at a date j from its cut u on: z saved markers in front, and behind them the list l of everything that the
   turns since the cut and the slot have left. How the slot came to its place is not part of it, for every turn adds P+3 cells. *)
Section Read.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
(* The cells of one turn that the slot at the date u holds already, unless the row has just called. *)
Definition slotBase := if u mod 4=?1 then 0 else P+3.
Definition rowList j z l := pricesFit d r j z /\
 (j-u)*(P+3)+u/2+slotBase<=cellsOf l+z /\ cellsOf l+wordsOf l+z<=(j-u)*(P+3)+u/2+3*P+9 /\
 (feeBound d r (j-1) -> good 0 (Pnx P+P/8+1) l).
Definition rowTape j z l T := trailR (passGaps d r j z) (tapeOf l T).
Lemma whole_list j z l w : rowList j z l -> feeBound d r (j-1) -> N.to_nat 512<=P -> Pnx P+P/8+1<=w ->
 let L:=marksOf (passGaps d r j z)++l in good 0 w L /\ cellsOf L=z+cellsOf l /\ wordsOf L=wordsOf l.
Proof.
 intros (Fit & _ & _ & Slot) Fee Big Lo L. unfold L. rewrite cellsOf_app,wordsOf_app,cellsOf_marks,wordsOf_marks,(proj1 Fit).
 split;[|split;reflexivity]. apply (leads_app _ _ _ enters).
 - apply marks_good. refine (Forall_impl _ _ (proj2 Fit)). intros g A.
   exact (ranged_up P _ g (row_after_cut.size_eighth 0 P P w Big ltac:(unfold Pnx;lia) ltac:(unfold Pnx in Lo;lia)) A).
 - refine (leads_more 0 0 _ _ _ _ _ (le_n _) _ (Slot Fee)). lia.
Qed.
Variable f:nat.
Hypotheses (Pl:plainRow d r) (Cl:slot_clear.settled d r f u) (U:9<=u) (Big:N.to_nat 512<=P).
(* One turn. The price at the marker 0 grows from turn to turn, so the last turn bounds every fee. *)
Theorem next_turn j z l : u<=j -> rowList j z l -> canKeep d r j z -> let h:=wideMarker d r j in let l':=turnList d r j z++l in
 rowList (S j) h l' /\ canKeep d r (S j) h /\ forall T,row_ascent.turnsTo P (row_turns.rowIn d r j) (rowTape j z l T) (rowTape (S j) h l' T).
Proof.
 intros J (Fit & Lo & Hi & Slot) K h l'. assert (Cj:slot_clear.settled d r f j) by (intros v V;apply Cl;lia).
 destruct (kept_marker d r j z (proj1 Pl) K) as (Z & _). fold h in Z.
 assert (B:128<=P) by lia.
 assert (Good:feeBound d r j -> good 0 (Pnx P+P/8+1) (turnList d r j z)).
 { intro Fee. refine (turn_good d r f Pl B 0 _ j z _ ltac:(lia) Cj Fee K Fit).
   exact (row_after_cut.size_eighth 0 P P (Pnx P+P/8+1) Big ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia)). }
 pose proof (turn_cells d r f Pl j z Cj K Fit) as (C & W). fold h in C.
 split;[|split;[exact (row_after_cut.keep_next d r j z (proj1 Pl) K)|]].
 - split;[exact (emitted_tags d r j Pl)|]. unfold l'. rewrite cellsOf_app,wordsOf_app. replace (S j-u) with (S (j-u)) by lia.
   split;[lia|]. split;[lia|]. rewrite Nat.sub_succ,Nat.sub_0_r. intro Fee. apply (leads_app _ _ _ enters);[exact (Good Fee)|]. refine (leads_more 0 0 _ _ _ _ _ (le_n _) (Nat.le_add_r _ _) (Slot _)).
   pose proof (row_after_cut.old_value d r j 0 (proj1 Pl) ltac:(lia)) as O. rewrite <-Nat.sub_1_r in O. unfold feeBound in *. lia.
 - intro T. unfold rowTape,l'. rewrite (tapeOf_app (turnList _ _ _ _)). exact (turn_walk d r f Pl j z _ Cj K).
Qed.
End Read.
Local Opaque rowPrice returnFields.
(* The original slot of a paid row, whatever the price at the date u. *)
Lemma returned_tape P v T : tapeOf (Mark (fst (fst v))::slotTail P v) T=slotTape P v T.
Proof. destruct v as [[G [a|]] [b|]];reflexivity. Qed.
(* What n turns at the slot of the cut u have left is the state of the row. *)
Lemma slot_row d r u n g l : let P:=dP d in 9<=u -> N.to_nat 512<=P -> pricesFit d r (u+n) (u/2) -> slotAfter P (returnFields d r u) n g l -> rowList d r u (u+n) (u/2) (Mark g::l).
Proof.
 intros P U Big Fit (Good & Size). split;[exact Fit|]. apply and_assoc. split;[|exact (fun _=>slot_good P g l Big Good)].
 pose proof (proj2 (proj2 Good)) as W. change (cellsOf (Mark g::l)) with (S (cellsOf l)). change (wordsOf (Mark g::l)) with (wordsOf l).
 replace (u+n-u) with n by lia. fold P. pose proof (word_older.slot_begun d r u U) as M. revert Size M. unfold slotBase. fold P.
 destruct (Nat.eqb_spec (u mod 4) 1) as [E|E];destruct (returnFields d r u) as [[G [a|]] [b|]];cbn;lia.
Qed.
Theorem returned_law d r u : let P:=dP d in let v:=returnFields d r u in
 root_last_turn.plainRow d r -> N.to_nat 512<=P -> (rowPrice d r (u-1)<=price_register.AP P)%Z -> slotOK P v -> 9<=u ->
 rowList d r u u (u/2) (Mark (fst (fst v))::slotTail P v).
Proof.
 intros P v Pl Big Cap Seen U. rewrite <-(Nat.add_0_r u) at 2.
 apply (slot_row d r u 0 (fst (fst v)) (slotTail P v) U Big);[rewrite Nat.add_0_r;exact (row_after_cut.original_prices d r u Pl ltac:(lia) Cap)|].
 exact (conj (paid_slot P v ltac:(lia) Seen) eq_refl).
Qed.
