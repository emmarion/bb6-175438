(* The costs of a register in closed form, and the digit counts at the sizes of a level. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent price_register register_climb register_jump size_level word_block word_bounds fall_early_word.
From L3 Require Import row_visit register_size.
Import register_jump price_register word_block child_behind_parent size_level row_visit.
Lemma kapG_le c n : (kapG c n <= 3 * N.of_nat n)%N.
Proof. unfold kapG. pose proof (word_bounds.cellsW_le (blkN n (LpN n - c))) as H. rewrite blkN_length in H. exact H. Qed.
Local Open Scope Z_scope.
Export price_register(AP).
Definition LN_ (n : nat) : Z := Z.of_N (LpN n).
(* The highest price of a fresh register, at the gap 0. *)
Lemma room_bounds n : 6 * LN_ n - 8 - 5 * Z.of_nat n <= AP n <= 6 * LN_ n - 8 - 2 * Z.of_nat n.
Proof. pose proof (kapG_le 3 n). unfold AP, LN_. lia. Qed.
Theorem toll_gen n : price_register.tollL n = 8 * Z.of_N (LpN n) - 2 * Z.of_nat n - 2 - Z.of_N (kapG 3 n).
Proof. unfold price_register.tollL, AP. lia. Qed.
(* The price that a register has when it brings the amount r. *)
Theorem priceOf_gen n r : priceOf n r = - 2 * Z.of_nat n - 8 - Z.of_N (kapG 3 n) - r.
Proof. unfold priceOf, AP. lia. Qed.
Lemma LpN_ge21 k : (2 <= k)%nat -> (21 <= LpN k)%N.
Proof. intro H. destruct k as [|[|k]]; try lia. rewrite !LpN_S. pose proof (LpN_pos k). lia. Qed.
Lemma P0_ge ka : (3 <= ka)%nat -> (N.to_nat 487 <= P0K ka)%nat.
Proof. intro K. pose proof (LpN_ge21 (ka - 1) ltac:(lia)). unfold P0K, lK. lia. Qed.
Theorem U16_gen n : U16 n = 8 * Z.of_N (LpN n) - 2 * Z.of_nat n + 2 - Z.of_N (kapG 3 n).
Proof. unfold U16. rewrite toll_gen. lia. Qed.
Local Open Scope nat_scope.
(* The constants of the gaps of a list and of its prices. *)
Local Open Scope Z_scope.
Definition dK (ka : nat) : Z := 60 * 2 ^ pK ka + 505 * p4 ka - 16.
Definition crK (ka : nat) : Z := 17 * (120 * 2 ^ pK ka + 1010 * p4 ka - 107).
Theorem hcr0_K ka : 0 <= crK ka.
Proof. unfold crK. rewrite ?p4_eq. pose proof (Z.pow_nonneg 2 (pK ka) ltac:(lia)). pose proof (four_pos ka). lia. Qed.
Local Open Scope N_scope.
Fixpoint PL (ka i : nat) : nat := match i with O => PK ka | S i' => Pnx (PL ka i') end.
(* Both widths have the same short tail calculation.  The level
   increases the large place value, the row the small one. *)
Lemma PL_fam ka i : N.of_nat (PL ka i) + 2 * LpN i = 46 * LpN (ka - 1 + i) + 12.
Proof.
  induction i as [|i IH].
  - rewrite Nat.add_0_r. change (LpN 0) with 1. cbn [PL]. unfold PK, P0K, lK. lia.
  - rewrite Nat.add_succ_r, !LpN_S. cbn [PL]. unfold Pnx. lia.
Qed.
(* The bound is a binary numeral: lia would walk through a unary one in every
   context that has it. *)
Definition RegSz (n : nat) : Prop := (N.to_nat 976 <= n)%nat /\ steady n 1.
(* One induction for every width: the level is the row 0. *)
Theorem regPL ka i : (3 <= ka)%nat -> RegSz (PL ka i).
Proof.
  intro K. split; [|apply (steady_regular (ka - 1 + i) i); [lia|apply PL_fam]].
  induction i as [|i IH]; [pose proof (P0_ge ka K); cbn [PL]; unfold PK; lia|]. cbn [PL]. unfold Pnx. lia.
Qed.
Theorem regP ka : (3 <= ka)%nat -> RegSz (PK ka).
Proof. exact (regPL ka 0). Qed.
Local Open Scope Z_scope.
Section Reg.
Variable n : nat.
Hypothesis HR : RegSz n.
Let Hn : (N.to_nat 976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Let H3 : kapG 3 n = (N.of_nat n + 2)%N. Proof. pose proof (proj2 HR n 3%N ltac:(lia) ltac:(lia)). lia. Qed.
Theorem AP_R : AP n = 6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10.
Proof. unfold AP. rewrite H3. lia. Qed.
Theorem KR_R : KR n = 24 * Z.of_N (LpN n) - 9 * Z.of_nat n - 4.
Proof. unfold KR, AP. rewrite H3. lia. Qed.
Theorem priceOf_R r : priceOf n r = - 3 * Z.of_nat (S n) - 7 - r.
Proof. rewrite (priceOf_gen n r), H3. lia. Qed.
Theorem UK_R : price_register.tollL n = 8 * Z.of_N (LpN n) - 3 * Z.of_nat n - 4.
Proof. rewrite (toll_gen n). rewrite H3. lia. Qed.
(* The one bound for a regular size: a line in n stays far below 4^n, and 4^n far below its square. *)
Lemma A_big : 1048576 * (12 * Z.of_nat n + 20) <= p4 n /\ 1048576 * p4 n <= p4 n * p4 n.
Proof. destruct (word_value.line_below (1048576 * 12) (1048576 * 20) 32 n ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) ltac:(lia)) as [_ L]. split; [lia|]. apply Z.mul_le_mono_nonneg_r; lia. Qed.
End Reg.
Local Open Scope N_scope.
Lemma pow_divide b x y : (0 <= x <= y)%Z -> (b ^ x | b ^ y)%Z.
Proof. intro H. exists (b ^ (y - x))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma P_four ka : (3 <= ka)%nat -> (Z.of_nat (PK ka) mod 4 = 0)%Z.
Proof. intro K. assert (E : N.of_nat (PK ka) = 46 * lK ka + 10) by (unfold PK, P0K; lia). unfold lK in E. replace (ka-1)%nat with (S (ka-2)) in E by lia. rewrite LpN_S in E. lia. Qed.
Local Open Scope Z_scope.
