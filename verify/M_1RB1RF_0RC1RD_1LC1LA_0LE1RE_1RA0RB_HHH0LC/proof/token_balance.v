(* The balance between a parent and its child over one cycle of merges, and the slot that a token leaves. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require child_of_merge merge_fee price_register register_state row_ascent row_price_bounds size_costs size_level token_formula token_tests
 token_window pair_turn level_number line_descent.
From L3 Require Import row_ascent merge_token row_table row_visit size_regular size_row.

Module pair_place.
Import size_level row_visit token_formula pair_turn merge_token.
Local Open Scope Z_scope.
Definition upperP ka := Pnx (PK ka).
Local Open Scope nat_scope.
(* Every contact of a turn compares one number, the amount of its index i and its age t, with 2^pK: a crossing is accepted below 1/5 of it, a merge is
   full below 11/75, and it is paid below 1/160. *)
Definition amount ka i t := Yq ka i (2+t).
Definition mergeOK ka i t := expOK i (2+t) /\ (160*amount ka i t<2^pK ka)%Z.
Definition mergeFull ka i t := expOK i (2+t) /\ (75*amount ka i t<11*2^pK ka)%Z.
(* The amount grows by 1021 from a crossing or a merge to the next crossing of the pair, and by 256 along the pair. *)
Lemma amount_next ka i t : (amount ka (i+2) (S t)=1021*amount ka i t)%Z.
Proof. unfold amount. replace (2+S t) with (S (2+t)) by lia. exact (token_formula.Yq_next ka i (2+t) ltac:(lia)). Qed.
Lemma amount_two ka i t : expOK i (2+t) -> (amount ka (i+2) t=256*amount ka i t)%Z.
Proof. exact (token_formula.Yq_shift ka i (2+t)). Qed.
Lemma crossing_amount ka i t : 3<=ka -> expOK i (2+t) -> (enables ka i t <-> (5*amount ka i t<2^pK ka)%Z).
Proof. intros K E. unfold enables,amount. rewrite (token_tests.cross_Y ka K i (2+t) E). tauto. Qed.
Lemma paid_full ka i t : mergeOK ka i t -> mergeFull ka i t.
Proof. intros (E & A). split;[exact E|]. pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)). lia. Qed.
Lemma full_enabled ka i t : 3<=ka -> mergeFull ka i t -> enables ka i t.
Proof. intros K (E & A). apply (crossing_amount ka i t K E). pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)). lia. Qed.
Definition smallIndex ka i j :=
 (4*Z.of_nat i+2*Z.of_nat j+2*Z.of_nat ka+15<=pK ka)%Z.
Lemma regular_index ka i t :
 expOK i (2+t) -> smallIndex ka i (2+t) -> mergeOK ka i t.
Proof. intros V B. exact (conj V (child_of_merge.price_bound ka i (2+t) ltac:(lia) V B)). Qed.
(* So does every index up to twelve levels: the opening pays everywhere. *)
Lemma early_index ka i t : 3<=ka -> expOK i (2+t) -> i<=12*ka -> mergeOK ka i t.
Proof. intros K V I. apply regular_index;[exact V|]. pose proof (token_window.pK_big ka). unfold smallIndex,expOK in *. lia. Qed.
(* A turn crosses at i, merges at i+2, crosses at i+4 and merges at i+6. With y for its first amount these contacts have the amounts y, 1021y,
   256*1021y and 1021*256*1021y. The last is the largest, so the turn can be made when that one is full, and it is paid when that one is paid. *)
Lemma turn_amount ka i t : expOK i (2+t) -> (amount ka (i+6) (S (S t))=1021*(256*(1021*amount ka i t)))%Z.
Proof.
 intro E. replace (i+6) with (i+2+2+2) by lia.
 rewrite (amount_next ka (i+2+2) (S t)),(amount_two ka (i+2) (S t)),(amount_next ka i t); try (unfold expOK in *;lia).
Qed.
Definition gates ka i t := expOK i (2+t) /\ mergeOK ka (i+6) (S (S t)).
Definition fullGates ka i t := expOK i (2+t) /\ mergeFull ka (i+6) (S (S t)).
Lemma gates_full ka i t : gates ka i t -> fullGates ka i t.
Proof. intros (E & A). exact (conj E (paid_full _ _ _ A)). Qed.
(* An accepted crossing shows that the merge before it was paid. *)
Lemma crossing_pays ka i t : 3<=ka -> expOK i (2+t) -> enables ka (i+2) t -> mergeOK ka i t.
Proof.
 intros K E C. split;[exact E|]. apply (crossing_amount ka _ _ K (proj1 C)) in C. rewrite (amount_two ka i t E) in C.
 pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)). lia.
Qed.
(* A full merge shows that the crossing before it was accepted, and that the merge before that was paid. *)
Lemma full_before ka i t : 3<=ka -> expOK i (2+t) -> mergeFull ka (i+4) (S t) -> mergeOK ka i t /\ enables ka (i+2) t.
Proof.
 intros K E (_ & A). assert (E2:expOK (i+2) (2+t)) by (unfold expOK in *;lia). replace (i+4) with (i+2+2) in A by lia.
 assert (C:enables ka (i+2) t).
 { apply (crossing_amount ka _ _ K E2). rewrite (amount_next ka) in A. pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)). lia. }
 exact (conj (crossing_pays ka i t K E C) C).
Qed.
Lemma turn_contacts ka i t : 3<=ka -> fullGates ka i t ->
 mergeOK ka i t /\ mergeOK ka (i+2) (S t) /\ enables ka (i+4) (S t) /\ mergeFull ka (i+6) (S (S t)).
Proof.
 intros K (E & L). pose proof (proj2 L) as F. rewrite (turn_amount ka i t E) in F. assert (E2:expOK (i+2) (2+S t) /\ expOK (i+4) (2+S t) /\ expOK (i+6) (2+S (S t))) by (unfold expOK in *;lia).
 destruct E2 as (E2 & E4 & E6). pose proof (amount_next ka i t) as A2. pose proof (amount_two ka (i+2) (S t) E2) as A4.
 replace (i+2+2) with (i+4) in A4 by lia. pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)).
 split;[split;[exact E|lia]|]. split;[split;[exact E2|lia]|]. split;[apply (crossing_amount ka _ _ K E4);lia|].
 exact L.
Qed.
Lemma turn_opened ka i t : 3<=ka -> fullGates ka i t -> enables ka i t.
Proof. intros K F. exact (full_enabled ka i t K (paid_full _ _ _ (proj1 (turn_contacts ka i t K F)))). Qed.
Lemma next_paid ka i t : 3<=ka -> fullGates ka i t -> enables ka (i+8) (S (S t)) -> gates ka i t.
Proof.
 intros K F N. destruct (turn_contacts ka i t K F) as (_ & _ & _ & E6 & _). replace (i+8) with (i+6+2) in N by lia.
 exact (conj (proj1 F) (crossing_pays ka _ _ K E6 N)).
Qed.
Definition fourMore k := S (S (S (S k))).
End pair_place.

Module token_balance.
Import size_level row_visit merge_token child_of_merge pair_place register_state row_price_bounds pair_turn size_costs row_table.
Local Open Scope Z_scope.
Lemma sizes_upper ka : upperP ka=(sizeM ka+sizeM ka)%nat.
Proof. unfold upperP,sizeM,Pnx,PEof. lia. Qed.
(* The prices of the four merges from the first one, and the price of the next eight dates. *)
Lemma three_direct ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 let j:=(2+t)%nat in let b:=reG 256 (crK ka) (remT ka i j) in let c:=scG 256 (crK ka) b in
 remT ka (i+2) (S j)=b /\ remT ka (i+4) (S j)=c /\ remT ka (i+6) (S (S j))=reG 256 (crK ka) c.
Proof.
 intros K H j b c.
 assert (E:expOK i j) by (unfold j,expOK in *;lia).
 assert (A:remT ka (i+2) (S j)=b) by (symmetry;apply token_formula.remT_re;unfold j;lia).
 assert (B:remT ka (i+4) (S j)=c).
 { replace (i+4)%nat with (i+2+2)%nat by lia.
   rewrite <- (token_window.remT_f ka K) by (unfold j,expOK in *;lia). rewrite A. reflexivity. }
 split;[exact A|]. split;[exact B|].
 replace (i+6)%nat with (i+4+2)%nat by lia.
 rewrite <-token_formula.remT_re,B by (unfold j;lia). reflexivity.
Qed.
Lemma cycle_shift ka i t :
 (3<=ka)%nat -> expOK i (2+t) -> let cr:=crK ka in
 remT ka (i+8) (2+S (S t))=scG 256 cr (reG 256 cr (scG 256 cr (reG 256 cr (remT ka i (2+t))))).
Proof.
 intros K V cr. destruct (three_direct ka i t K V) as (_ & _ & D). fold cr in D. rewrite <-D.
 replace (i+8)%nat with (i+6+2)%nat by lia. symmetry. apply (token_window.remT_f ka K). unfold expOK in *;lia.
Qed.
(* The token that the four merges from (i,t) on give back. *)
Definition carried ka i t := Z.to_N (merge_fee.token (PK ka) (remT ka (i+6) (S (S (2+t)))) (cycleGap ka i (2+t))).
Lemma carry_token ka i t : (3<=ka)%nat -> gates ka i t -> 3*p4 (upperP ka)<=Z.of_N (carried ka i t-2).
Proof.
 intros K (E & _ & B).
 destruct (child_of_merge.narrow_test ka i (2+t) K ltac:(lia) ltac:(unfold expOK in *;lia) B) as (L & U).
 pose proof (merge_fee.token_floor (PK ka) (remT ka (i+6) (S (S (2+t)))) (cycleGap ka i (2+t)) (size_row.regA_PL ka 0 K)
   (merge_token.rem_nonneg ka (i+6) (S (S (2+t))) K ltac:(unfold expOK in *;lia))) as F. unfold upperP,carried. lia.
Qed.
Local Open Scope nat_scope.
Definition balanceAt ka i t := balanced ka (remT ka i (2+t)).
Local Open Scope Z_scope.
Local Opaque Z.of_nat N.of_nat.
(* The last of the four merges at (i,t) fits. *)
Definition margin ka i t := smallIndex ka (i+6) (4+t).
Local Transparent Z.of_nat N.of_nat.
Lemma raised_power P : p4 (Pnx P)=65536*(p4 P)^4.
Proof. replace (Pnx P) with (8+(P+P+(P+P)))%nat by (unfold Pnx;lia). rewrite !p4plus. change (p4 8) with 65536. ring. Qed.
Definition qHigh ka := (2*S (upperP ka)+2)%nat.

Lemma high_eq ka : qHigh ka=PEof (upperP ka).
Proof. unfold qHigh,PEof. lia. Qed.
Notation tollL := price_register.tollL.
End token_balance.

Module pair_amount.
Import price_register size_costs size_row row_table row_ascent register_state.
Local Open Scope Z_scope.
Lemma costs_positive P : RegSz P -> 0<=KR P /\ 0<=tollL P.
Proof.
 intro R. destruct (row_constants.costs_R P R) as (K & U & _). exact (conj K U).
Qed.
Lemma merge_floor P M : RegA P -> 0<=M -> 200*p4 (P+P)<=MRof P M.
Proof.
 intros [R [C _]] U. unfold MRof,mergeValue. rewrite (Tthr_R P C),p4plus.
 pose proof (proj1 (proj1 (row_constants.price_limits _ R))). pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ (four_pos P)) U). lia.
Qed.
End pair_amount.
