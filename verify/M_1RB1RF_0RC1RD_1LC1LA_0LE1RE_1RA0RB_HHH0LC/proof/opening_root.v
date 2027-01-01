(* The opening brings the root to its state at date 0 with a loose row in front of it. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import visit_step.
From L3 Require row_order row_turns.
From L3 Require merge_fee line_descent level_death list_read pair_placed pair_three root_shift root_date_index child_of_merge train_left root_turn
 root_free visit_loose_row pair_turn.
From L3 Require Import row_ascent row_visit merge_token size_row token_balance.
From L3 Require level_number register_state sweep_tape machine_rules.
Import size_level ListNotations.

Import Individual62 register_jump row_visit merge_token level_number child_of_merge pair_place pair_three root_date_index pair_placed root_shift
 pair_turn register_state row_gaps register_round sweep_tape machine_rules train_left list_read level_death.
Local Open Scope nat_scope.

(* The gap in front of a loose row is the first gap of the train that ends in it. *)
Lemma loose_word P u T : row_visit.tapeZ P (row_turns.singleton P u) T=train Long (S P) (N.to_nat (Z.to_N (u-token_balance.tollL P))) T.
Proof.
 unfold row_turns.singleton,visit_slot.loose. cbn [tapeZ tapeA tapeB trailR].
 rewrite train_S. rewrite LpN_eq. replace (N.to_nat (6*N.of_nat (Lp P))) with (6*Lp P) by lia. reflexivity.
Qed.
(* A gap of v blanks behind the last pair of a level gives the root its seed, as an amount that comes back gives the seed of any row: the
   first stripe of the root closes, and one round of three pairs brings the root to its date 0 with a loose row in front. The stripe closes at
   row 12 on a regular level, where it already has one pair, or at row 9 on a line, where it has none. *)
Theorem date_zero o m v Rt : let ka:=S m+2 in let P:=upperP ka in let i:=12-3*origin o in let t:=1-origin o in
 (3*p4 (P+5)<=Z.of_nat v)%Z ->
 exists u dst,row_order.seeds P v u /\
 row_visit.ready (ls (leftFrom ka i (Lres m)) (btoks (stripe ka (i-2) t))) ([S0]^^v *> Rt) -[tm]->+ dst /\
 freeAtO o m (row_visit.tapeZ P (row_turns.singleton P u) Rt) 0 dst.
Proof.
 intros ka P i t Amount. assert (K:3<=ka) by (unfold ka;lia). assert (A:origin o<=1) by (destruct o;cbn;lia).
 assert (Z1:S (S (sizeM ka))<=P+5) by (unfold P,upperP,row_visit.Pnx;unfold sizeM,row_visit.PEof;clear;lia).
 pose proof (pair_place.early_index ka i t K ltac:(unfold expOK,i,t;lia) ltac:(unfold i;lia)) as I1.
 pose proof (pair_place.early_index ka (i+2) (S t) K ltac:(unfold expOK,i,t;lia) ltac:(unfold i;lia)) as I2.
 (* the first stripe *)
 assert (Ei:i-2+2=i) by (unfold i;lia). rewrite <-nat_N_Z in Amount.
 destruct (line_descent.lower_room ka i t (N.of_nat v) (P+5) K (proj1 I1) ltac:(unfold P,upperP,row_visit.Pnx;lia) Amount) as (Fund & Low).
 destruct (pair_three.place_under ka (i-2) t (N.of_nat v) (leftFrom ka (i+2) (Lres m)) Rt K ltac:(apply list_read.early_fits;unfold i;lia) ltac:(unfold i,t;lia)
   ltac:(rewrite Ei;apply (pair_place.full_enabled ka _ _ K),pair_place.paid_full,I1) Fund) as (_ & _ & Close).
 rewrite Ei,Nat2N.id in Close. set (W:=hold (PK ka) _ _) in *. rewrite <-(left_pair ka i _ K) in Close by (apply list_read.early_fits;unfold i;lia).
 (* the round *)
 destruct (early_cycle ka i (S t) W (leftFrom ka (i+8) (Lres m)) Rt (P+5) K ltac:(unfold i;lia) ltac:(unfold i,t;lia) Z1 Low) as (_ & _ & c & Go & C).
 set (u:=merge_fee.further (PK ka) _ _ _) in C.
 assert (I:indexO o 0=i /\ countO o 0=t) by (unfold indexO,countO,i,t;lia). destruct I as (I & J).
 pose proof (early_room o m 0 K) as M. pose proof (room_gates o m 0 M 0 ltac:(lia)) as G0. pose proof (room_gates o m 0 M 1 ltac:(lia)) as G1. pose proof G0 as G2. rewrite I,J in G2. change (S m+2) with ka in G2.
 assert (N1:2*pairsO o 0<2*pairsO o 1) by (unfold pairsO;lia). pose proof (Nat.lt_trans _ _ _ N1 (room_list o m 0 M)) as N0.
 destruct (shift_return_word o m 0 (row_visit.tapeZ P (row_turns.singleton P u) Rt)
   (conj N0 (conj G0 (pair_place.gates_full _ _ _ G1)))) as (dst & Rise & Free).
 (* the seed: both contacts and the child are paid *)
 assert (Seed:row_order.seeds P v u).
 { destruct (child_of_merge.narrow_test ka i (2+t) K ltac:(lia) ltac:(unfold expOK,i,t;lia) (proj2 (proj2 G2))) as (Lo & Hi).
   apply (fun H=>child_of_merge.paid_band ka _ _ K (proj1 H) (proj2 H)) in I1,I2.
   pose proof (rem_nonneg ka i (2+t) K ltac:(unfold expOK,i,t;lia)) as R0. pose proof (rem_nonneg ka (i+2) (2+S t) K ltac:(unfold expOK,i,t;lia)) as R2.
   rewrite p4plus,nat_N_Z in Amount. change (p4 5) with 1024%Z in Amount. pose proof (fourS P). pose proof (four_pos P).
   exact (row_order.seed_law (PK ka) (remT ka (i+6) (S (S (2+t)))) (cycleGap ka i (2+t)) (remT ka i (2+t)) (remT ka (i+2) (2+S t)) v (size_row.regA_PL ka 0 K)
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change (Pnx (PK ka)) with P;lia)). }
 exists u,dst. split;[exact Seed|]. split;[|exact Free]. refine (progress_trans _ _ _ _ Close _).
 change (S m+2) with ka in Rise. rewrite loose_word,(proj1 (next_date o 0)),(proj2 (next_date o 0)),I,J in Rise.
 do 3 (rewrite left_pair by (exact K || (apply list_read.early_fits;unfold i;lia))).
 replace (i+2+2+2+2) with (i+8) by lia. replace (i+2+2) with (i+4) by lia. replace (i+4+2) with (i+6) by lia.
 refine (progress_trans _ _ _ _ Go (progress_trans _ _ _ _ (row_visit.toll_walk P u _ _ _ _ ltac:(unfold P,upperP,Pnx;lia) ltac:(pose proof (proj1 (proj1 Seed));pose proof (four_pos P);lia) C) _)).
 rewrite (walkS_chr _ _ (6*LpN P+2) _ (6*Lp P) ltac:(rewrite LpN_eq;lia)),row_visit.ready_zeros.
 refine (evstep_progress_trans _ _ _ _ (row_visit.label_back _ _ _ (brings_two C)) Rise).
Qed.
(* The end of every opening, from the gap v in which the first stripe of the root closes to the root at its date 0.
   The word T behind the gap is what a turn of size h leaves, so the rows find there what every later visit finds. *)
Theorem late_opening o n v h i top r T :
 let ka:=level n in let P:=upperP ka in let a:=12-3*origin o in let t:=1-origin o in
 (3*p4 (P+5)<=Z.of_nat v<=120*p4 h)%Z -> visit_loose_row.spacing P h -> root_turn.kept i top (root_turn.behind o r) false h T ->
 exists dst,row_visit.ready (ls (leftFrom ka a (Lres (S n))) (btoks (stripe ka (a-2) t))) ([S0]^^v *> T) -[tm]->+ dst /\
  root_free.registerAt o n (visit_loose_row.dbHeight P h) i top r dst.
Proof.
 intros ka P a t (Lo & Hi) Size Kept. destruct (date_zero o (S n) v T Lo) as (u & dst & ((U1 & U2) & _) & Run & Free).
 change (upperP (S (S n)+2)) with P in U1,U2,Free. exists dst. split;[exact Run|]. exists h,u,T. split;[exact (conj Size eq_refl)|].
 split;[|exact (conj Kept Free)]. split;[exact U1|].
 pose proof (compare_p4 (5+h) (row_visit.PEof P) ltac:(unfold visit_loose_row.spacing in Size;lia)) as Top.
 rewrite p4plus in Top. change (p4 5) with 1024%Z in Top. pose proof (four_pos h). fold ka P. lia.
Qed.
