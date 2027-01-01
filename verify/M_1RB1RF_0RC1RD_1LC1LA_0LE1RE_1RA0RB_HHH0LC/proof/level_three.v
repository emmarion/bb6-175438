(* Level three from its recorded start to its end. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require contact_height contact_over frozen_train level_death list_read machine_rules opening_register opening_root pair_first pair_placed
 pair_start pair_three rear_forms register_end register_state root_date_index root_free root_row root_turn route_form row_gaps row_tenth size_costs
 size_level slot_two_words start_number stop_last suffix_cross sweep_tape.
From L3 Require Import counter_levels frozen_word row_table row_visit stop_opening stop_price token_balance visit_contact.
Import ListNotations.
Import counter_level_three sweep_tape machine_rules rear_forms level_death register_end register_state size_level suffix_cross row_gaps pair_placed
 opening_register list_read row_visit pair_place row_table root_date_index stop_opening route_form pair_three pair_first stop_price.
Local Open Scope nat_scope.
(* The far side of the start is a frozen word, like that of any level. *)
Definition far3 := right_at register_state.K1 3834.
(* The gap left at the first death pays for the way to the contact. *)
Lemma death3 : exists g,start3 -[tm]->+ DthAt 0 false g far3 /\ (2*power 2445+p4 980<=Z.of_nat g<=p4 6358)%Z.
Proof.
 unfold start3. change (frozen_word.fzB 3835 ([S1] *> 0inf)) with far3.
 assert (B:(2*power 2445+p4 980<=Z.of_N start_number.Fb00_e2-level_death.startPrice 0 0<=p4 6358)%Z).
 { unfold level_death.startPrice. cbv zeta. rewrite size_costs.toll_gen. split;apply Z.leb_le;vm_compute;reflexivity. }
 pose proof (four_pos 980). assert (0<power 2445)%Z by (unfold power;apply four_pos).
 destruct (at_death false 0 start_number.Fb00_e2 far3 ltac:(lia)) as (g & E & Run).
 exists g. split;[exact Run|]. rewrite E. exact B.
Qed.
(* The first ascent of level three crosses its far side with the size 10195. *)
Theorem contact3 : exists dst,start3 -[tm]->+ dst /\ crosses 10195 (ls (leftFrom 3 12 (Lres 0)) (btoks (stripe 3 10 1))) dst.
Proof.
 destruct death3 as (gd & First & Lo & Hi). set (d:=(2*power 2445)%Z) in *.
 assert (Pw:(0<power 2445)%Z) by (unfold power;apply four_pos).
 destruct (regular_ascent 0 far3 d gd) as (h & dst & Far & Low & Run & (I & B & Mid & Mass & Hold)).
 - change (power 2445<=d)%Z. unfold d. lia.
 - change (S 0+2) with 3.
   change (pair_first.wide (P0K 3)) with 975.
   pose proof (register_size.compare_p4 977 980 ltac:(lia)) as Z1. rewrite (fourS 976) in Z1. pose proof (four_pos 976). lia.
 - exists dst. split;[exact (progress_trans _ _ _ _ First Run)|].
   change (d-power 2445<=Z.of_nat h)%Z in Far. unfold d in Far. change (S 0+2) with 3 in Mass,Mid,Hold.
   assert (E:visit_contact.sizeD (S (pair_place.upperP 3)) (2445-2)=6361) by reflexivity.
   assert (Q:3834+visit_contact.sizeD (S (pair_place.upperP 3)) (2445-2)=10195) by reflexivity.
   assert (Rear:pair_start.next_size (P0K 3)=2445) by reflexivity.
   rewrite Rear in Hold. rewrite <-Q. refine (root_free.cross_leaf register_state.K1 3834 (S (pair_place.upperP 3)) 2445 h _ _ _ dst _ _ (visit_contact.scalesD 3) Mid Mass Hold).
   + rewrite E. unfold frozen_train.far_scale. repeat split;apply Nat.leb_le;reflexivity.
   + split;[lia|]. change (Z.of_nat h<=p4 6358)%Z. lia.
Qed.
Local Notation P := (upperP 3).
Lemma sizes : upperP 3=N.to_nat 3912 /\ Pnx (upperP 3)=N.to_nat 15656 /\ size_level.P0K 3=N.to_nat 487.
Proof. repeat split. Qed.
Lemma bits : (463<=pK 3)%Z.
Proof. apply Z.leb_le. reflexivity. Qed.
(* The stop of the last turn, visit nine: four crossings. *)
Lemma stop9 : passAt (route_even false 0 eq_refl eq_refl) 9.
Proof.
 apply (stop_last.stop_pass _ 9 true Second);[unfold pairsO;cbn [origin];change (cntA 0 false) with 119;lia|].
 change (stopAt 3 (indexO false 11) (countO false 11) true Second). refine (conj _ (conj _ (conj _ _))).
 all:first [apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Qed.
(* lia reads numbers of this size only as integers. *)
Lemma nums : (Z.of_nat 10190=10190 /\ Z.of_nat 10195=10195 /\ Z.of_nat 15656=15656 /\ Z.of_nat 9813=9813)%Z.
Proof. repeat split. Qed.
Ltac big := pose proof nums;lia.
Local Notation First := (fun p=>10195<=p<=10195+2).
(* The whole level. The root is itself the contact row and the entry 0 of the table: its visits 0 to 8 are free, visit 2 pays, and
   visit nine is the last turn. *)
Theorem level3_end : exists dst,start3 -[tm]->+ dst /\ contact_over.at_level 0 dst.
Proof.
 destruct contact3 as (c & Begin & s & p & v & Tl & Band & Cross). set (R:=suffix s p) in Cross.
 assert (TR:tailAt First R) by (exists s,p;exact (conj eq_refl Tl)).
 destruct sizes as (E1 & E2 & K3).
 assert (Enough:(3*p4 (P+5)<=Z.of_nat v)%Z).
 { pose proof (register_size.compare_p4 (S (P+5)) 10195 ltac:(big)) as A. rewrite fourS in A. pose proof (register_size.compare_p4 1 (P+5) ltac:(lia)) as F. change (p4 1) with 4%Z in F.
   destruct Band as (L & _). clear - A F L. lia. }
 assert (Wide:2*P+7<=10195 /\ 10195+7<=Pnx P) by (split;[rewrite E1|rewrite E2];big).
 destruct (opening_root.date_zero false 0 v R Enough) as (u & c0 & Seed & Go & At0).
 destruct (root_row.root_serves false 0 9 (fun j J=>root_turn.room_budget false 0 j (root_date_index.room_bound false 0 j ltac:(change (S 0+2) with 3;pose proof bits;lia)))) as (Flat & Pay).
 destruct (row_tenth.ten_base (root 3) (root_amount.before false 3) 9 u First R (freeAtO false 0) c0 (row_tenth.inward false 3 0 (le_n _)) (le_n 9)
   (proj2 (row_tenth.large_seed P 10195 v Wide Band) u Seed) (fun p=>row_tenth.guard P 10195 p ltac:(rewrite E1;big) Wide) TR Flat (fun Q D A z=>Pay Q D A 2 z ltac:(lia)) At0)
   as (T & c9 & X & w & Rear & Run & At9 & Up9 & Hold).
 rewrite root_row.clock in Up9 by lia. destruct (root_turn.shift_first false 0 X 9 c9 _ At9 Up9) as (c1 & Turn & Site).
 (* the route leaves the register of width 9813 directly in front of the contact row *)
 assert (P1:128<=P<=P) by (rewrite E1;big).
 assert (Lo:stop_opening.baseH 3 P<=9813+1+0) by (unfold stop_opening.baseH;rewrite E1,K3;big). assert (Hi:9813+2+0+0<=13*P) by (rewrite E1;big).
 assert (Tail:tailAt (contact_height.behindRow 3 P) T).
 { destruct Rear as (s1 & p1 & Suf & p2 & F1 & Near). exists s1,p1. split;[exact Suf|].
   change (contact_height.behindRow 3 P p1). change (dP (root 3)) with P in Near. unfold contact_height.behindRow.
   cbv beta in F1. rewrite E1. rewrite E2 in Near. rewrite K3. clear - F1 Near. big. }
 destruct (contact_over.over_suffix true 0 T c1 Tail
  (contact_over.over_rows (c:=true) (m:=0) (w:=9813) (l:=[]) (D:=P) (lo:=stop_opening.baseH 3 P) (hi:=13*P) Hold P1
   (slot_two_words.leads_nil _ _ _ _ (fun _ E=>E)) Lo Hi
   ltac:(unfold stop_opening.baseH;lia) (stop9 _ _ Site))) as (dst & Move & At).
 exists dst. split;[|exact At]. exact (progress_trans _ _ _ _ Begin (progress_trans _ _ _ _ Cross (progress_trans _ _ _ _ Go (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Turn Move))))).
Qed.
