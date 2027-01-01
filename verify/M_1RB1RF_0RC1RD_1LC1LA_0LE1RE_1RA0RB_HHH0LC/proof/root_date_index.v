(* The dates of the root, its index in the list of pairs, and how the next date is reached. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_of_merge level_death list_read mass_growth merge_fee pair_first pair_three register_state row_gaps row_price_bounds size_costs
 size_level sweep_tape pair_turn.
From L3 Require Import child_enter merge_token row_table row_visit token_balance visit_step.
Import merge_token pair_three register_state size_level size_costs row_table pair_turn row_gaps row_visit child_of_merge pair_place token_balance
 merge_fee child_enter visit_slot visit_threshold visit_step sweep_tape level_death pair_first list_read row_price_bounds mass_growth.
Local Open Scope nat_scope.
(* t counts earlier tokens on the stripe. At t=0 this is the opening. *)
Theorem early_cycle ka i t W l r z :
 3<=ka -> i+6<=12*ka -> 2*t<i ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_N W)%Z ->
 placed_ascent ka i t W l r z.
Proof.
 intros H I J U V.
 apply three_pairs;[exact H|apply list_read.early_fits;lia|exact J| |exact U|exact V].
 apply paid_full,early_index;[exact H|unfold pair_turn.expOK;lia|lia].
Qed.
Local Open Scope Z_scope.
(* The level is the row of growth 256: eight dates of its list are one block. *)
Theorem balance_at ka i t :
 (3<=ka)%nat -> gates ka i t -> mergeFull ka (i+8+2) (S (S (S t))) ->
 further (PK ka) (remT ka (i+8+6) (S (S (2+S (S t))))) (cycleGap ka (i+8) (2+S (S t)))
  (save (PK ka) (carried ka i t-2) (remT ka (i+8) (2+S (S t))) (remT ka (i+8+2) (S (2+S (S t)))))=token_balance.balanceAt ka i t.
Proof.
 intros K G F. pose proof (carry_token ka i t K G) as L. pose proof (proj1 G) as H. apply (fun A=>full_band ka _ _ K (proj1 A) (proj2 A)) in F.
 assert (J:expOK (i+8) (2+S (S t))) by (unfold expOK in *;lia).
 destruct (three_direct _ _ _ K H) as (B1 & C1 & D1). destruct (three_direct _ _ _ K J) as (B2 & C2 & D2).
 pose proof (cycle_price ka i (2+t) K ltac:(unfold expOK in *;lia)) as X. pose proof (cycle_price ka (i+8) (2+S (S t)) K ltac:(unfold expOK in *;lia)) as X'.
 assert (T:(carried ka i t-2)%N=returnGap (PK ka) (remT ka (i+6) (S (S (2+t)))) (cycleGap ka i (2+t))) by reflexivity.
 change (2+S (S (S t)))%nat with (S (2+S (S t))). rewrite T,D2,B2,(cycle_shift ka i t K H). rewrite D1.
 rewrite B2,C2,(cycle_shift ka i t K H) in X'. rewrite B1,C1 in X.
 apply (block_sends (PK ka) 256 (crK ka) (remT ka i (2+t)) _ _ X X').
 - exact (regA_PL ka 0 K).
 - unfold rich. rewrite <-D1,<-T. unfold upperP,Pnx in L. replace (4*PK ka+8)%nat with (S (S (S (S (S (S (S (S (PK ka+PK ka+(PK ka+PK ka)))))))))) in L by lia.
   rewrite !fourS,!p4plus in L. pose proof (four_pos (PK ka)). nia.
 - rewrite <-(cycle_shift ka i t K H). exact (rem_nonneg ka _ _ K J).
 - rewrite <-(cycle_shift ka i t K H),<-B2. unfold price_charge_at.callable,price_charge_at.chargeAt in F. change (2+S (S (S t)))%nat with (S (2+S (S t))) in F. pose proof (four_pos (PK ka)). lia.
Qed.
Local Open Scope nat_scope.
(* The dates are those of the root's entry in the table. The opening has
   the date 1. At date 0 a loose row stands in front of the root (opening_root.date_zero). *)
Definition pairsO (o:bool) Q := 14-2*origin o+4*Q.
Definition indexO (o:bool) Q := 12-3*origin o+8*Q.
Definition countO (o:bool) Q := 1-origin o+2*Q.
Definition atDateO o ka Q := balanceAt ka (indexO o Q) (countO o Q).
Definition roomAtO o m Q := margin (S m+2) (indexO o (S (S Q))) (countO o (S (S Q))).
Lemma room_list o m Q : roomAtO o m Q -> 2*pairsO o (S Q)<cntA m o.
Proof.
 intro H. pose proof (list_length o m) as E. cbv zeta in E.
 unfold roomAtO,margin,pair_place.smallIndex,indexO,countO,pairsO in *. destruct o;cbn [origin] in *;destruct (Nat.even m);lia.
Qed.
Definition freeLeftO o m Q :=
 let ka:=S m+2 in
 ls (leftFrom ka (firstIndex o (pairsO o Q)) (Lres m)) (btoks (blocks ka (indexO o (S Q)+6) (countO o (S (S Q))))).
(* A free ascent always joins two consecutive carries. The first group
   of four merges is paid. The last merge of the second group need only be full: the root that has just passed
   its last turn stands in a free state too. *)
Definition freeAtO o m X Q c :=
 let ka:=S m+2 in let k:=pairsO o Q in let i:=indexO o Q in let t:=countO o Q in
 let j:=indexO o (S Q) in let d:=countO o (S Q) in
 2*k<=cntA m o /\
 (gates ka i t /\ fullGates ka j d) /\
 brings (upperP ka) (atDateO o ka Q) (carried ka j d) (freeLeftO o m Q) X c.
Lemma index_line o Q : relayIndex o (pairsO o Q) (indexO o Q).
Proof. unfold relayIndex,firstIndex,pairsO,indexO. destruct o;cbn [origin];lia. Qed.
Lemma next_date o Q :
 indexO o (S Q)=indexO o Q+8 /\ countO o (S Q)=S (S (countO o Q)).
Proof. unfold indexO,countO. destruct o;cbn [origin];lia. Qed.
Lemma date_line o Q : 4*countO o Q+8<=indexO o Q.
Proof. unfold countO,indexO. destruct o;cbn [origin];lia. Qed.
Lemma room_gates o m Q : roomAtO o m Q -> forall j,j<=S (S Q) -> gates (S m+2) (indexO o j) (countO o j).
Proof.
 intros M j J. apply pair_three.margin_pays;[exact (date_line o j)|].
 unfold roomAtO,margin,pair_place.smallIndex,indexO,countO in *. lia.
Qed.
(* The room of the root up to the date Q, as one inequality. *)
Lemma room_bound o m Q : let k:=S m+2 in (36*Z.of_nat Q+169+2*Z.of_nat k<=size_level.pK k)%Z -> roomAtO o m Q.
Proof. intro k. unfold roomAtO,indexO,countO,margin,pair_place.smallIndex. fold k. destruct o;cbn [origin];lia. Qed.
(* No price can refuse these turns yet. At level 4 the date 1 is one of them. *)
Lemma early_room o m Q : 3+Q<=S m+2 -> roomAtO o m Q.
Proof. intro H. apply room_bound. pose proof (pair_three.pK_wide (S m+2) ltac:(lia)). lia. Qed.
(* The amount of the root takes the step of a row from date to date. *)
Theorem date_step o ka Q : 3<=ka -> atDateO o ka (S Q)=(lam2*atDateO o ka Q+kap2K ka)%Z.
Proof.
 intro K. unfold atDateO,balanceAt. destruct (next_date o Q) as (-> & ->). pose proof (date_line o Q).
 rewrite (cycle_shift ka (indexO o Q) (countO o Q) ltac:(lia) ltac:(unfold expOK;lia)). apply link_next.
Qed.
