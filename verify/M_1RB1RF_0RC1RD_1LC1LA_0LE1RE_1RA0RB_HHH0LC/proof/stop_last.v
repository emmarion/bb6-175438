(* The six stops of the root: which contact of its last turn is refused, and what the register reads that comes back. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require level_death level_number machine_rules pair_first pair_three register_state root_date_index root_last_turn route_form row_after_cut
 row_turns size_costs size_level slot_two_words slot_above root_shift margin_range strip_head token_formula trail_broad turn_half pair_turn.
From L3 Require Import cut_table merge_token merge_short row_table row_visit size_regular slot_clear stop_opening stop_price strip_row token_balance
 register_size.
Import machine_rules size_level pair_turn token_formula pair_first pair_three size_regular root_date_index stop_price token_balance pair_place
 row_visit Individual62 route_form stop_opening level_number.
Local Open Scope nat_scope.
(* The token that the last turn carried has it. *)
Lemma carried_open k i t : 3<=k -> fullGates k i t -> openToken k (i+6) (S (S t)) (carried k i t-2)%N.
Proof.
 intros K F. destruct (turn_half.token_room k i t K F) as (Lo & Up & Rg). pose proof (proj1 (proj1 (trail_broad.last_gap k K))).
 split;[unfold margin_range.ranged;lia|]. split;[exact Rg|]. intro P.
 exact (root_last_turn.big_gap k _ (carry_token k i t K (conj (proj1 F) P))).
Qed.
(* The slot that a merge of the same turn returned has it too. *)
Lemma returned_open k i t : 3<=k -> merge_token.enables k i t -> openToken k i t (row_ascent.middleFee (PK k) (remT k i (2+t))).
Proof.
 intros K E. destruct (turn_half.gain_res k i t K E) as (Rg & _ & Up). pose proof (turn_half.gain_big k i t K E) as Big. pose proof (register_size.four_pos (PK k)).
 split;[unfold margin_range.ranged;lia|exact (conj Rg (fun _=>Big))].
Qed.
(* From the last turn of the root to its refused contact: the six stops stand at slots of the four phases. *)
Theorem refused_slot o m q four x R src : 2*pairsO o q+18<=cntA m o -> stopAt (S m+2) (indexO o (S (S q))) (countO o (S (S q))) four x ->
 root_turn.beforeShiftO o m q R src -> exists mid,src -[tm]->* mid /\ slotStop o m q R mid.
Proof.
 set (k:=S m+2). set (j:=indexO o (S (S q))). set (d:=countO o (S (S q))). intros Space Test Start. assert (K:3<=k) by (unfold k;lia).
 assert (J8:4*d+8<=j) by exact (date_line o (S (S q))). pose proof (root_shift.shift_pair o q:firstIndex o (pairsO o q)=j) as Ej.
 pose proof (Z.pow_nonneg 2 (size_level.pK k) ltac:(lia)) as Pos.
 assert (Case:four=false /\ x=Opening \/ (four=true \/ x<>Opening)) by (destruct four,x;auto;right;right;discriminate).
 destruct Case as [(-> & ->)|Behind].
 - (* phase 0: the token of the turn before covers the last gap *)
   destruct Start as (Full & ->). destruct Test as (E & Bad). cbn [turnStop refusedAt] in Bad. pose proof (next_date o (S q)) as (_ & Ed).
   assert (Ei:j=indexO o (S q)+6+2) by (unfold j,indexO;lia).
   pose proof (pair_place.full_enabled k _ _ K (proj2 (proj2 (proj2 (pair_place.turn_contacts k _ _ K Full))))) as En.
   pose proof (carried_open k _ _ K Full) as Tok. rewrite <-Ed in En,Tok. fold d in En,Tok.
   eexists. split;[constructor|]. exists (carried k (indexO o (S q)) (countO o (S q))-2)%N,(@None N),(@None N),0%Z,0%Z.
   set (g:=(carried k (indexO o (S q)) (countO o (S q))-2)%N) in *.
   change (pair_three.slot m o (pairsO o q) d g (level_death.Lres m) R (row_visit.ready (freeLeftO o m q) ([S0]^^(N.to_nat g) *> R)) /\
     (11*2^size_level.pK k<=75*amount k (j+0) d)%Z /\ slot_above.slotShape (PK k) (slot_clear.floorR k 0) (remT k (j+0) (2+d)) 0 0 (g,None,None)). rewrite Nat.add_0_r.
   split;[|split;[lia|]].
   + split;rewrite Ej,Ei,Nat.add_sub.
     * exact (proj2 (merge_token.enable_down k _ d (1+d) K En ltac:(lia))).
     * unfold root_date_index.freeLeftO,walkS. cbv zeta. fold k d. rewrite Ej,Ei. replace (N.to_nat (g+2)) with (S (S (N.to_nat g))) by lia. reflexivity.
   + rewrite Ei in *. exact (opening_shape k _ d _ None K En Bad Tok eq_refl).
 - destruct (turn_half.stop_arrival o m q R four x src ltac:(unfold pair_place.fourMore;lia) Test Behind Start) as (mid & Path & (A & _ & After) & _).
   exists mid. split;[exact (progress_evstep _ _ _ Path)|]. fold k j d in A,After. unfold turn_half.afterFirst in After. cbv zeta in After. fold k in After. rewrite Ej in After.
   pose proof (stop_opens k j d four x K Test Behind) as One.
   assert (Old:four=true -> merge_token.enables k (j+2) (S d) /\ slot_two_words.oldAt (PK k) 3 (Some (row_ascent.save (PK k) (carried k (indexO o (S q)) (countO o (S q))-2) (remT k j (2+d)) (remT k (j+2) (S (2+d)))))).
   { intros ->. pose proof (pair_place.full_enabled k _ _ K (first_made k j d x Test)) as Two. split;[exact Two|]. exact (slot_two_words.old_paid _ _ (turn_half.rear_price_at k _ _ j d K A One Two)). }
   assert (Kind:x=Opening \/ x<>Opening) by (destruct x;[left;reflexivity|right;discriminate..]). destruct Kind as [Op|Ne].
   + (* phase 2: the first merge has returned the slot, with an older word behind it *)
     subst x. destruct Behind as [->|X];[|contradiction (X eq_refl)]. destruct (Old eq_refl) as (Two & Word). destruct Test as (_ & _ & Bad).
     eexists _,(@None N),(Some _),0%Z,0%Z. cbv zeta. split;[exact After|].
     assert (Low:(2^size_level.pK k<=5*amount k (j+2+2) (S d))%Z) by (rewrite (amount_two k (j+2) (S d) (proj1 Two)),(amount_next k j d);exact Bad).
     pose proof (opening_shape k (j+2) (S d) _ _ K Two Low (returned_open k (j+2) (S d) K Two) Word) as Shape.
     replace (j+2+2) with (j+4) in Low,Shape by lia. split;[change (11*2^size_level.pK k<=75*amount k (j+4) (S d))%Z;lia|exact Shape].
   + (* phases 1 and 3: the slot has a fee, and in the second half an older word *)
     destruct (stop_amount k j d four x K Test Ne) as (_ & _ & Low). pose proof (fun w b E=>stop_fee k j d four x w b K E Test Ne) as Fee.
     destruct four;cbn [halfIndex halfAge] in Low.
     * destruct (Old eq_refl) as (_ & Word). replace (j+4+2) with (j+6) in Low by lia.
       eexists (L6K k),(Some _),(Some _),_,_. cbv zeta. split;[destruct x;[contradiction (Ne eq_refl)|exact After..]|].
       exact (conj Low (Fee _ (Some _) eq_refl eq_refl J8 Word _)).
     * eexists (L6K k),(Some _),(@None N),_,_. cbv zeta. split;[exact After|].
       exact (conj Low (Fee _ None eq_refl (merge_short.gap_two k _ _ j d K One A) J8 eq_refl _)).
Qed.
Theorem stop_pass {c o m} (RT:Route c o m) q four x : 2*pairsO o q+18<=cntA m o -> stopAt (S m+2) (indexO o (S (S q))) (countO o (S (S q))) four x -> passAt RT q.
Proof.
 intros Space Test R src Start. destruct (refused_slot o m q four x R src Space Test Start) as (mid & Run & At).
 exact (reaches_after _ _ _ _ _ _ Run (slot_read RT q R mid Space At)).
Qed.
Local Opaque row_turns.lastTurnO row_turns.firstAmount size_level.pK.
(* Every turn before the last one q is full, so the register reaches the turn q, and there one of the six contacts is refused: an opening
   crossing or a later contact of a half (stop_pass). The turn before also bounds the fee that the root can still ask. *)
Theorem last_visit o n : let k:=level n in let q:=row_turns.lastTurnO o k in
 row_after_cut.feeBound (row_table.root k) (root_amount.before o k) q /\ forall c (RT:Route c o (S n)),passAt RT q.
Proof.
 intros k q. assert (K:4<=k) by (unfold k,level;lia).
 pose proof (proj1 (cut_root.root_dates o k K)) as Late. pose proof (root_last_turn.origin_age o k K) as One. fold q in Late.
 destruct (root_last_turn.turn_date o k K) as (Last & Full & _). fold q in Last,Full.
 pose proof (root_last_turn.turn_limit o n q (root_last_turn.turn_room o k K)) as Space.
 split.
 { specialize (Full (q-1) ltac:(lia)). apply Z.ltb_lt in Full.
   pose proof (strip_row.fee_cap o k (q-1) K ltac:(lia)) as Fee. replace (S (q-1)) with q in Fee by lia. exact Fee. }
 destruct (turn_cases (2^pK k) (row_turns.firstAmount o k q)) as [F|(b & x & Test)];[apply Z.ltb_ge in Last;lia|].
 assert (Stop:stopAt k (indexO o (S (S q))) (countO o (S (S q))) b x) by (split;[pose proof (date_line o (S (S q)));unfold expOK;lia|exact Test]).
 intros c RT. exact (stop_pass RT q b x ltac:(lia) Stop).
Qed.
