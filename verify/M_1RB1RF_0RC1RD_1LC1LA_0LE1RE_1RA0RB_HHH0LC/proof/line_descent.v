(* The sizes and gaps on the way down of a line, and the gap that a token leaves when it is placed. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require frozen_open list_read machine_rules pair_first price_register register_cost register_jump register_late register_state row_gaps
 size_costs sweep_tape size_level token_formula train_left pair_turn.
From L3 Require Import row_ascent counter_level frozen_word level_wake merge_token row_visit size_regular size_row.
Import ListNotations.
Import size_level pair_first register_late counter_level_numbers level_wake frozen_open merge_token row_visit register_state register_cost
 machine_rules register_jump row_constants list_read token_formula pair_turn row_gaps train_left size_row sweep_tape.
Local Open Scope Z_scope.
Notation PbS n q := (2 * lp (S (S n)) + 5 + q)%nat.
Local Open Scope nat_scope.
Definition t0 n := lp (S (S n)).
Definition height ka := countT ka+sizeM ka.
Definition depth n := sizeV (t0 n)+S (height (S (S n)+2)).
(* Every size of a line is linear in the size t of its level; child_enter.line_sizes goes on from here. *)
Theorem sizes n : 20<=t0 n /\ P0K (S (S n)+2)=2*t0 n+3 /\ S (height (S (S n)+2))=14*t0 n+38 /\ depth n=21*t0 n+55.
Proof.
 destruct (facts n) as (_ & _ & M & Q). pose proof (lev_pa (S n)).
 unfold depth,height,sizeM,countT,tsize,PEof,PK,sizeV,t0. rewrite (lp_S (S n)) in *. unfold aL in *. lia.
Qed.
Definition ample z g := (1024*p4 z<=Z.of_nat g)%Z.
Definition slack z h := (256*p4 z<=Z.of_nat h)%Z.
Definition frozen0 z g r := WOv (S (S z)) *> [S0]^^g *> r.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Open Scope Z_scope.
(* A stripe closes in front of G blanks, whether these were a token of the walk or the end of the walk.
   Its last contact and its marker leave hold P G r of them, and they take at most 32·LpN P. *)
Definition sufficient ka G := 32*Z.of_N (LpN (PK ka))+p4 (PK ka)<=Z.of_N G.
Lemma lower_exact ka i t G :
 (3<=ka)%nat -> expOK i (2+t) -> sufficient ka G -> let w:=hold (PK ka) G (remT ka i (2+t)) in
 Z.of_N G<=Z.of_N w+32*Z.of_N (LpN (PK ka)) /\ 3*Z.of_N w=3*Z.of_N G+20-4*tokJ ka i (2+t).
Proof.
 intros K E S1 w. pose proof (rem_nonneg ka i (2+t) K E) as T. pose proof (size_costs.regP ka K) as R.
 pose proof (tok_div3 ka i (2+t)) as D. rewrite (size_costs.KR_R _ R) in D.
 unfold sufficient in S1. pose proof (four_pos (PK ka)).
 unfold w,hold,gz. rewrite (size_costs.KR_R _ R),(size_costs.UK_R _ R). lia.
Qed.
Theorem lower_room ka i t G z :
 (3<=ka)%nat -> expOK i (2+t) -> (S (S (S (PK ka)))<=z)%nat -> 3*p4 z<=Z.of_N G ->
 sufficient ka G /\ 2*p4 z<=Z.of_N (hold (PK ka) G (remT ka i (2+t))).
Proof.
 intros K E J M. pose proof (compare_p4 _ _ J) as C. rewrite !fourS in C. pose proof (register_size.L_A (PK ka)) as L.
 pose proof (four_pos (PK ka)). assert (S1:sufficient ka G) by (unfold sufficient;lia).
 split;[exact S1|]. pose proof (proj1 (lower_exact ka i t G K E S1)). lia.
Qed.
Lemma carry_funds ka x :
 (3<=ka)%nat -> 0<=x -> sufficient ka (middleFee (PK ka) x).
Proof.
 intros K T. pose proof (four_pos (PK ka)). pose proof (Z.mul_nonneg_nonneg (128*p4 (PK ka)+1) x ltac:(lia) T).
 pose proof (price_limits (PK ka) (size_costs.regPL ka 0 K)) as L. pose proof (size_costs.KR_R _ (size_costs.regP ka K)) as R.
 pose proof (register_size.L_A (PK ka)) as Q.
 assert (B:1001*p4 (PK ka)<=OGc (PK ka)).
 { pose proof (PZ ka). pose proof (lZ ka K). pose proof (row_constants.p4_lin (PK ka) ltac:(unfold PK;lia)).
   assert (C:100<=p4 (PK ka)) by (unfold PK in *;lia). clear - L C. nia. }
 unfold sufficient,middleFee. lia.
Qed.
Local Open Scope nat_scope.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N price_register.KR register_jump.LpN.
(* At a landing, adding one token costs the same amount whether
   the incoming gap was the end of a walk or a fresh token. *)
Lemma place_reading ka i t l G r w c :
 3<=ka -> arrives ka i t G l r c ->
 (3*Z.of_N w=3*Z.of_N G+20-4*tokJ ka i (2+t))%Z ->
 c -[tm]->+
 walkS l (blocks ka i (S t)) (6*LpN (PK ka)+2) (train Long (PK ka) (N.to_nat w) r).
Proof.
 intros K (_ & D & C & ->) V. pose proof (tok_div3 ka i (2+t)) as T. set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 pose proof (size_costs.UK_R _ (size_costs.regP ka K)) as Toll. pose proof (size_costs.KR_R _ (size_costs.regP ka K)) as E. fold p in E,Toll.
 assert (P1:1<=p) by (unfold p,PK;lia). pose proof (visit_landing.contact_brings (ls l (btoks (blocks ka i t))) r C) as B.
 replace (price_register.KR p+6-3*z)%Z with (tokJ ka i (2+t)) in B by lia.
 pose proof (toll_walk p (Z.of_N G-4+4*z-price_register.KR p) _ _ _ _ P1 ltac:(lia) B) as Go. replace (Z.to_N (_-price_register.tollL p)) with w in Go by lia.
 rewrite more_block. unfold walkS in *. change (?x::?b) with ([x]++b). rewrite btoks_app,tape_walk.ls_append. exact Go.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N price_register.KR register_jump.LpN.
Local Open Scope nat_scope.
(* A full merge in front of a wide gap overflows and leaves half of the gap. *)
Lemma ample_guard ka i t w z :
 3<=ka -> price_charge_at.callable (PK ka) (remT ka i (2+t)) -> S (S (sizeM ka))<=z ->
 (2*p4 z<=Z.of_N w)%Z ->
 (MRof (PK ka) (remT ka i (2+t))<=Z.of_N w-4)%Z /\ (p4 z<=Z.of_N (wordGap (PK ka) w (remT ka i (2+t))))%Z.
Proof.
 intros K H Q W.
 unfold price_charge_at.callable,price_charge_at.chargeAt in H. pose proof (register_size.L_A (PK ka)) as L.
 pose proof (price_charge.bill_below (PK ka) (regA_PL ka 0 K) (remT ka i (2+t)) 352 ltac:(lia)) as M.
 change (PEof (PK ka)) with (sizeM ka) in M.
 pose proof (compare_p4 _ _ Q) as Y. rewrite !fourS in Y. pose proof (four_pos (sizeM ka)) as Pos.
 pose proof (visit_landing.Tthr_range (sizeM ka)) as Tt. pose proof (row_constants.p4_lin (sizeM ka) ltac:(unfold sizeM,PEof,PK,P0K;lia)) as Lin.
 unfold wordGap,MRof. change (PEof (PK ka)) with (sizeM ka). lia.
Qed.
Definition at_B n g r :=
 frozen_word.fzB (front (t0 n)) ([S1] *> [S0]^^g *> r).
