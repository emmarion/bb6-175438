(* From the shift of the root to the refused contact of a half turn, and what a full merge gives back. *)
From BusyCoq Require Import Individual62.
From Coq Require Import ZArith Lia.
From L3 Require slot_law child_of_merge frozen_contact_table frozen_train level_death list_read machine_rules merge_fee pair_first pair_placed
 pair_three register_residue register_state root_date_index root_shift size_costs size_level token_formula token_window trail_broad word_older
 trail_words.
From L3 Require Import row_ascent frozen_word level_wake merge_token row_table row_visit stop_price token_balance.
Import child_of_merge row_ascent machine_rules pair_walk pair_first row_visit merge_token pair_place token_balance pair_three stop_price
 register_state list_read root_date_index level_death root_shift size_level size_costs row_table merge_fee register_residue token_formula.
Local Open Scope nat_scope.
(* The tape at the refused contact of the turn, behind the word W that the opening crossing placed. A half that was opened stands in
   front of its slot, whatever refuses it there. The second half reads the word that the first full merge left, and has the older word behind it. *)
Definition afterFirst m irr k t W l r (four:bool) x dst :=
 let ka:=S m+2 in let i:=firstIndex irr k in let b:=remT ka (i+2) (S (2+t)) in let rest:=row_visit.tapeB (PK ka) (Some (wordGap (PK ka) W b)) r in
 if four then match x with
  | Opening=>pair_three.slot m irr (S (S k)) (S t) (middleFee (PK ka) b) l rest dst
  | _=>placed_slot m irr (S (S (S k))) (S (S t)) (cycleGap ka i (2+t)) l rest dst
  end
 else placed_slot m irr (S k) (S t) W l r dst.
Theorem run_after_first m irr k t W l r c four x :
 let ka:=S m+2 in let i:=firstIndex irr k in
 2*fourMore k<cntA m irr -> 4*t+8<=i ->
 stopAt ka i t four x -> (2*p4 (upperP ka)<=Z.of_N W)%Z ->
 placed_slot m irr (S k) (S t) W l r c ->
 exists dst,c -[tm]->* dst /\ afterFirst m irr k t W l r four x dst.
Proof.
 intros ka i J L Test R H. unfold fourMore in J.
 destruct four;[|exists c;exact (conj (evstep_refl _ _) H)].
 assert (K:3<=ka) by (unfold ka;lia).
 assert (U:S (S (sizeM ka))<=upperP ka).
 { rewrite (sizes_upper ka). unfold sizeM,PEof. lia. }
 assert (Fit:forall a,a<=i+7 -> list_read.fits ka a).
 { intros a I. apply (list_fits irr). unfold i,firstIndex in *. lia. }
 pose proof (first_made ka i t x Test) as Full.
 destruct (through_slots ka i (S t) W (leftFrom ka (i+6) l) r (upperP ka) K
   (Fit (i+6) ltac:(lia)) ltac:(lia) Full U R) as (_ & Path & Next).
 unfold placed_slot,pair_three.slot in H. rewrite index_next,Nat.add_sub in H. destruct H as (_ & ->). fold ka i.
 rewrite (left_pair ka (i+2) _ K (Fit (S (i+2)) ltac:(lia))). replace (i+2+2) with (i+4) by lia.
 rewrite (left_pair ka (i+4) _ K (Fit (S (i+4)) ltac:(lia))). replace (i+4+2) with (i+6) by lia.
 assert (Later:enables ka (i+4) (S t) -> exists dst,
  pair_placed.placed ka i (S t) (residual ka (i+2) 2 (residual ka (i+4) 2 (leftFrom ka (i+6) l))) W r -[tm]->* dst /\
  placed_slot m irr (S (S (S k))) (S (S t)) (cycleGap ka i (2+t)) l (row_visit.tapeB (PK ka) (Some (wordGap (PK ka) W (remT ka (i+2) (S (2+t))))) r) dst).
 { intro C. destruct (Next C) as (_ & Run). eexists. split;[exact (progress_evstep _ _ _ Run)|].
   unfold placed_slot,pair_three.slot. rewrite !index_next,Nat.add_sub. fold ka i. replace (i+2+2) with (i+4) by lia. replace (i+4+2) with (i+6) by lia. exact (conj (proj2 C) eq_refl). }
 destruct x;cbv beta iota delta [afterFirst].
 - eexists. split;[exact (progress_evstep _ _ _ Path)|].
   unfold pair_three.slot. rewrite !index_next,Nat.add_sub. fold ka i. replace (i+2+2) with (i+4) by lia.
   rewrite (left_pair ka (i+4) _ K (Fit (S (i+4)) ltac:(lia))). replace (i+4+2) with (i+6) by lia.
   exact (conj (proj2 (enable_down ka _ _ (1+S t) ltac:(lia) (full_enabled ka _ _ K Full) ltac:(lia))) eq_refl).
 - exact (Later (proj1 (stop_amount ka i t true Second K Test ltac:(discriminate)))).
 - exact (Later (proj1 (stop_amount ka i t true Shorter K Test ltac:(discriminate)))).
Qed.
Local Opaque upperP.
(* Both origins shift from date Q into the same first placement.
   The stop test determines how much further the tape advances. *)
Definition afterShift o m Q Rr j d four x dst :=
 let ka:=S m+2 in let b:=indexO o (S Q) in let u:=countO o (S Q) in
 gates ka b u /\
 let w:=hold (PK ka) (carried ka b u-2) (remT ka j (2+d)) in
 (2*p4 (upperP ka)<=Z.of_N w)%Z /\
 afterFirst m o (pairsO o Q) d w (Lres m) Rr four x dst.
Theorem stop_arrival o m Q Rr four y c :
 let ka:=S m+2 in let k:=pairsO o Q in let b:=indexO o (S Q) in let u:=countO o (S Q) in
 let j:=indexO o (S (S Q)) in let d:=countO o (S (S Q)) in
 2*fourMore k<cntA m o ->
 stopAt ka j d four y -> four=true \/ y<>Opening -> root_turn.beforeShiftO o m Q Rr c ->
 exists dst,c -[tm]->+ dst /\ afterShift o m Q Rr j d four y dst /\ firstIndex o k=j.
Proof.
 intros ka k b u j d Count Test Behind (Full & ->). pose proof (stop_opens ka j d four y ltac:(unfold ka;lia) Test Behind) as En.
 assert (A:gates ka b u).
 { apply (next_paid ka b u ltac:(unfold ka;lia) Full). unfold b,u. destruct (next_date o (S Q)) as (<- & <-). exact En. }
 destruct (shift_placeO o m Q Rr (Nat.lt_le_incl _ _ Count) A En) as (Bound & mid & Move & Placed).
 pose proof (shift_pair o Q) as Ej. fold k in Ej. fold b j in Ej. rewrite <-Ej in Test,En.
 destruct (run_after_first m o k d _ _ _ mid four y Count ltac:(rewrite Ej;exact (date_line o _)) Test Bound Placed) as (dst & Run & After).
 exists dst. split.
 - exact (progress_evstep_trans _ _ _ _ Move Run).
 - split;[|exact Ej]. split;[exact A|]. exact (conj Bound After).
Qed.
Local Transparent upperP.
Local Open Scope Z_scope.
(* What four merges give back: a rich gap, as soon as the last one is full. *)
Theorem carried_token k i t : (3<=k)%nat -> fullGates k i t -> slot_law.richToken (PK k) (Z.of_N (carried k i t)-2).
Proof.
 intros K G. destruct (turn_contacts k i t K G) as (_ & (E2 & M2) & E3 & Ex & W).
 pose proof (paid_band k _ _ K E2 M2) as U. pose proof (rem_nonneg k _ _ K E2) as B. pose proof (token_window.rem_four k K _ _ E2) as Db. pose proof (token_window.rem_four k K _ _ Ex) as Dx.
 assert (Z:slot_law.richToken (PK k) (token (PK k) (remT k (i+6) (2+S (S t))) (cycleGap k i (2+t))-2)).
 { apply (slot_law.token_line (PK k) _ _ _ (regA_PL k 0 K) (scale_four k K) B); [clear - U;lia|exact (enabled_rem k _ _ K E3)|exact (rem_nonneg k _ _ K Ex)|exact (full_band k _ _ K Ex W)|clear - Db Dx;lia]. }
 unfold carried. change (S (S (2+t))) with (2+S (S t))%nat. rewrite Z2N.id; [exact Z|]. destruct Z as ((L & _) & _). pose proof (four_pos (PK k)). clear - L H. nia.
Qed.
(* So it can stand in the slot of the next turn, paid or not. *)
Lemma token_room k i t : (3<=k)%nat -> fullGates k i t ->
 let g:=(carried k i t-2)%N in (size_regular.size_regular.L6K k<=g)%N /\ Z.of_N g<=64*p4 (upperP k) /\ rN g=3%nat.
Proof.
 intros K F g. destruct (carried_token k i t K F) as ((L & U) & R). change (Pnx (PK k)) with (upperP k) in U.
 pose proof (four_pos (PK k)) as A. pose proof (four_pos (upperP k)). pose proof (register_size.L_A (PK k)) as Lp.
 unfold g. split;[nia|]. split;[lia|]. unfold rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,N2Z.inj_sub by lia. exact R.
Qed.
Import frozen_train frozen_word.
(* The older word that the second half leaves is paid in the row FromOdd. By slot_two_words.old_paid it is then paid from every front. *)
Theorem rear_price_at k i t j d :
 (3<=k)%nat -> gates k i t ->
 enables k j d -> enables k (j+2) (S d) ->
 word_older.paid frozen_contact_table.FromOdd (PK k) (save (PK k) (carried k i t-2) (remT k j (2+d)) (remT k (j+2) (S (2+d)))) 3.
Proof.
 intros K G M1 M2. destruct (carried_token k i t K (gates_full _ _ _ G)) as ((T1 & T2) & T3).
 destruct (enabled_rem _ _ _ K M1) as (a0 & a1). destruct (enabled_rem _ _ _ K M2) as (b0 & b1).
 set (X:=carried k i t) in *. set (a:=remT k j (2+d)) in *. set (b:=remT k (j+2) (2+S d)) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R. pose proof (scale_four k K) as M. pose proof (A_big _ (proj1 R)) as A.
 destruct (slot_law.word_charges (PK k)) as (Le & Pay & U & D). specialize (D M).
 pose proof (level_wake.wide_square (PK k) (Pnx (PK k)) ltac:(unfold Pnx;lia)).
 destruct (slot_law.hold_law (PK k) R (X-2)%N a ltac:(lia) (conj a0 a1)) as (Hs & Hd).
 destruct (slot_law.word_law (PK k) R M (hold (PK k) (X-2)%N a) b (frozenCost (PK k)) ltac:(lia) ltac:(lia) ltac:(split;lia)) as (Pr & Digit).
 change 3 with 3%nat. rewrite <-Digit. apply word_older.price_paid;[exact (proj1 (proj2 R))|unfold priceB;exact Pr|discriminate].
Qed.
Theorem gain_res k i t :
 (3<=k)%nat -> enables k i t ->
 let g:=middleFee (PK k) (remT k i (2+t)) in
 rN g=3%nat /\ 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g<=64*p4 (upperP k).
Proof.
 intros K E g. destruct (enabled_rem _ _ _ K E) as (Lo & Hi).
 pose proof (token_window.rem_four k K i (2+t) (proj1 E)) as Digit.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 destruct (slot_law.gain_law _ R (scale_four k K) _ Lo) as (_ & L & H & M). specialize (H ltac:(lia)).
 pose proof (level_wake.wide_square (PK k) (Pnx (PK k)) ltac:(unfold Pnx;lia)) as Sp.
 change (Pnx (PK k)) with (upperP k) in Sp.
 split;[apply (rN_of _ 3)|];unfold g;lia.
Qed.
Lemma gain_big k i t : (3<=k)%nat -> enables k i t -> 12*p4 (PK k)+64<=Z.of_N (middleFee (PK k) (remT k i (2+t))).
Proof.
 intros K E. pose proof (proj1 (proj2 (gain_res k i t K E))) as G.
 pose proof (proj2 (trail_broad.large_scale k K)) as B. clear - G B. nia.
Qed.
Local Open Scope nat_scope.
Lemma count_smallO o m : cntA m o<=P0K (S m+2).
Proof.
 pose proof (pair_three.list_length o m) as J. cbv zeta in J.
 unfold pK in J. destruct (Nat.even m);lia.
Qed.
