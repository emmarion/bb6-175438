(* The child of a merge: its value and counter from the gap of its parent, and the test that it passes. *)
From BusyCoq Require Import Individual62.
From Coq Require Import NArith ZArith Lia.
From L3 Require list_read mass_growth merge_fee register_state row_ascent row_price_bounds size_costs size_level token_formula token_tests
 token_window pair_turn.
From L3 Require Import row_ascent merge_token row_visit size_regular size_row.
Import size_row size_level row_visit merge_token pair_turn row_ascent register_state merge_fee size_costs token_formula token_tests.
Local Open Scope Z_scope.
Definition childWidth ka := (2*PK ka+3)%nat.
Lemma width_eq ka :
 sizeM ka=S (childWidth ka) /\ sizeM ka=(2*S (PK ka)+2)%nat.
Proof. unfold sizeM,PEof,childWidth. lia. Qed.
(* The gap in front of the last merge of a round is the fee of the two prices before it. *)
Definition cycleGap ka i j := train_cost (PK ka) (remT ka (i+2) (S j)) (remT ka (i+4) (S j)).
(* A gap of at least p4 z cells pays for the climb, and half of that is still behind the child. *)
Lemma gap_child ka z g :
 (3<=ka)%nat -> (S (S (sizeM ka))<=z)%nat -> p4 z<=Z.of_N g ->
 childRoom (PK ka) g /\ p4 z<=2*thirdGap (PK ka) g.
Proof.
 intros K Q G. pose proof (compare_p4 _ _ Q) as E. rewrite !fourS in E.
 pose proof (register_size.LpN_Z (childWidth ka)) as L. rewrite <- (proj1 (width_eq ka)) in L.
 pose proof (fee_R (PK ka) (chPL ka 0 K) (regPL ka 1 K)) as H. fold (childWidth ka) in H.
 pose proof (row_constants.p4_lin (sizeM ka-2) ltac:(unfold sizeM,row_visit.PEof,PK;pose proof (list_read.PZ ka);pose proof (list_read.lZ ka K);lia)) as M.
 pose proof (register_size.p4plus 2 (sizeM ka-2)) as M2.
 replace (2+(sizeM ka-2))%nat with (sizeM ka) in M2 by (unfold sizeM,row_visit.PEof;lia).
 change (register_size.p4 2) with 16%Z in M2.
 assert (A:row_visit.Pnx (PK ka)=(2*sizeM ka)%nat /\ sizeM ka=(2*PK ka+4)%nat) by (unfold sizeM,row_visit.PEof,row_visit.Pnx;lia).
 unfold childRoom,thirdGap. fold (childWidth ka). split;lia.
Qed.
(* Count from the first paid pair, at (i+2,j+1). This includes the
   opening, whose preceding pair has no level-two price. *)
Lemma cycle_price ka i j : (3<=ka)%nat -> expOK (i+2) (S j) ->
 Z.of_N (cycleGap ka i j)=hitCost (PK ka) (remT ka (i+2) (S j)) (remT ka (i+4) (S j)).
Proof.
 intros K E. apply (train_price _ _ _ (size_costs.regP ka K));apply merge_token.rem_nonneg;(exact K||unfold expOK in *;lia).
Qed.
Lemma test_limits ka i j k n :
 (3<=ka)%nat -> (1<=j)%nat -> expOK (i+2) (S j) ->
 0<k -> n<=24*k -> k*(12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (S (S j)))<=n*p4 (PK ka) ->
 let y:=hitValue (PK ka) (remT ka (i+6) (S (S j))) (Z.of_N (cycleGap ka i j)) in
 3<=y /\ 8*k*y<n*p4 (2*S (PK ka)+2).
Proof.
 intros K J E A N H y. pose proof (merge_token.rem_nonneg ka (i+2) (S j) K E) as R.
 unfold y. rewrite (cycle_price ka i j K E).
 pose proof (token_window.remT_f ka K (i+2) (S j) E) as F. replace (i+2+2)%nat with (i+4)%nat in F by lia.
 pose proof (token_formula.remT_re ka (i+4) (S j) ltac:(lia)) as G.
 replace (i+4+2)%nat with (i+6)%nat in G by lia. unfold row_price_bounds.reG,mass_growth.muL in G.
 pose proof (hcr0_K ka). pose proof (four_pos (PK ka)).
 apply merge_fee.hit_range;[exact (size_costs.regPL ka 0 K)|lia|lia|nia|exact A|exact H].
Qed.
(* The rest of a price stays in the first quarter of the register when 160 times its amount is below 2^pK, and below 88/15 of the unit when the
   merge is full. *)
Lemma paid_band ka i j : (3<=ka)%nat -> expOK i j -> 160*Yq ka i j<2^pK ka -> 12*Z.of_nat (PK ka)+16+4*remT ka i j<=p4 (PK ka).
Proof.
  intros K E A. apply (band_Y ka K i j E) in A.
  pose proof (tok_div3 ka i j) as T. rewrite (token_window.KR_form ka K) in T. rewrite token_window.width. unfold PK,pK in *. lia.
Qed.
Lemma full_band ka i j : (3<=ka)%nat -> expOK i j -> 75*Yq ka i j<11*2^pK ka -> price_charge_at.callable (PK ka) (remT ka i j).
Proof. intros K E. exact (proj2 (Price.full_or_short ka i j K E)). Qed.

(* The exponent margin pays for the merge. *)
Lemma price_bound ka i j :
 (2<=j)%nat -> 0<=expZ i j ->
 4*Z.of_nat i+2*Z.of_nat j+2*Z.of_nat ka+15<=pK ka ->
 160*Yq ka i j<2^pK ka.
Proof.
 intros J E I.
 pose proof (four_pos ka) as U.
   eapply Z.lt_le_trans;[|exact (Z.pow_le_mono_r 2 _ _ ltac:(lia) I)].
   replace (4*Z.of_nat i+2*Z.of_nat j+2*Z.of_nat ka+15) with (2*Z.of_nat ka+25+10*Z.of_nat (j-2)+expZ i j) by (unfold expZ;lia).
   rewrite !Z.pow_add_r,!Z.pow_mul_r by lia. change (2^2) with 4. change (2^10) with 1024. change (2^25) with 33554432. unfold Yq. fold (expZ i j).
   pose proof (Z.pow_pos_nonneg 2 (expZ i j) ltac:(lia) E) as P. pose proof (Z.pow_pos_nonneg 1021 (Z.of_nat (j-2)) ltac:(lia) ltac:(lia)) as Q.
   pose proof (Z.pow_le_mono_l 1021 1024 (Z.of_nat (j-2)) ltac:(lia)) as L.
   rewrite !Z.mul_assoc. apply Z.mul_lt_mono_pos_r;[exact P|]. eapply Z.lt_le_trans with (p4 ka*33554432*1021^Z.of_nat (j-2));[|apply Z.mul_le_mono_nonneg_l;lia].
   apply Z.mul_lt_mono_pos_r;[exact Q|]. unfold cqK. lia.
Qed.
(* A last merge that is full, paid or not, keeps the child inside its law. *)
Lemma wide_test ka i j :
 (3<=ka)%nat -> (1<=j)%nat -> expOK (i+2) (S j) -> 75*Yq ka (i+6) (S (S j))<11*2^pK ka ->
 let y:=hitValue (PK ka) (remT ka (i+6) (S (S j))) (Z.of_N (cycleGap ka i j)) in
 3<=y /\ 15*y<44*p4 (2*S (PK ka)+2).
Proof.
 intros K J E B. apply full_band in B;[|exact K|unfold expOK in *;lia]. unfold price_charge_at.callable,price_charge_at.chargeAt in B.
 destruct (test_limits ka i j 15 352 K J E ltac:(lia) ltac:(lia) ltac:(lia)) as (L & T).
 split;lia.
Qed.
Lemma narrow_test ka i j :
 (3<=ka)%nat -> (1<=j)%nat -> expOK (i+2) (S j) -> 160*Yq ka (i+6) (S (S j))<2^pK ka ->
 let y:=hitValue (PK ka) (remT ka (i+6) (S (S j))) (Z.of_N (cycleGap ka i j)) in
 3<=y /\ 8*y<p4 (2*S (PK ka)+2).
Proof.
 intros K J E B. apply paid_band in B;[|exact K|unfold expOK in *;lia].
 destruct (test_limits ka i j 1 1 K J E ltac:(lia) ltac:(lia) ltac:(lia)) as (L & T).
 split;lia.
Qed.
