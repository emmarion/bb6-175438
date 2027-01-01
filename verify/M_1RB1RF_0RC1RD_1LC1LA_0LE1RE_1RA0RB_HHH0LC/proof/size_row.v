(* The register size of every row of a level, and that all of them are regular. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_cost register_jump size_costs size_level word_cell_count word_top row_ascent.
From L3 Require Import row_visit size_regular register_size.

Module size_row.
Import register_jump row_visit size_level size_costs child_cost word_cell_count.
Local Open Scope N_scope.
(* The child of a row of size n has the size 2n+3. *)
Definition ChSz (n : nat) : Prop := steady (2 * n + 3) 2.
Theorem chPL ka i : (3 <= ka)%nat -> ChSz (PL ka i).
Proof. intro K. pose proof (PL_fam ka i). apply (steady_child (ka - 1 + i) i); lia. Qed.
Local Open Scope Z_scope.
Definition CONL (n : nat) : Z := 18*Z.of_nat n+13-64*p4 n.
Section Ch.
Variable n : nat.
Hypothesis HR : RegSz n.
Hypothesis HC : ChSz n.
Hypothesis HR2 : RegSz (Pnx n).
Let Hn : (N.to_nat 976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Theorem fee_R : parentFee (2 * n + 3) = 8 * Z.of_N (LpN (2 * n + 3)) + 6 * Z.of_nat n + 30.
Proof.
  clear Hn HR. rewrite (parentFee_R (2 * n + 3) ltac:(lia)); [lia|pose proof (HC (2 * n + 3)%nat 2%N); lia|].
  replace (2 * (2 * n + 3) + 2)%nat with (Pnx n) by (unfold Pnx; lia). exact HR2.
Qed.
Theorem Tthr_R : Tthr (PEof n) = 6 * Z.of_nat n + 14.
Proof.
  clear Hn HR. replace (PEof n) with (2 * n + 4)%nat by (unfold PEof; lia). unfold Tthr, k1. rewrite word_top.kapZ_eq. pose proof (HC (2 * n + 4)%nat 1%N). lia.
Qed.
End Ch.
Local Open Scope Z_scope.
Definition RegA (n : nat) : Prop := RegSz n /\ ChSz n /\ RegSz (Pnx n).
Theorem regA_PL ka i : (3 <= ka)%nat -> RegA (PL ka i).
Proof. intro Hk. split; [exact (regPL ka i Hk)|]. split; [exact (chPL ka i Hk)|exact (regPL ka (S i) Hk)]. Qed.
End size_row.

Module price_charge.
Import row_visit size_costs size_row.
Local Open Scope Z_scope.
(* the bill in closed form: one linear identity in a*a, a*r, a*n and a *)
Lemma bill_form n (HS:RegA n) r : let a:=p4 n in
 1000000<=a /\ 0<=Z.of_nat n /\ 12*Z.of_nat n+4<=4*a /\ p4 (PEof n)=256*(a*a) /\
 15*mergeValue n r=1920*(a*r)+4096*(a*a)+5760*(a*Z.of_nat n)+7680*a-76.
Proof.
 intro a. pose proof (proj1 HS) as HR.
 pose proof (A_big _ HR). split;[lia|]. split;[lia|]. split;[lia|].
 split.
 - replace (PEof n) with (4+(n+n))%nat by (unfold PEof;lia). rewrite !p4plus. change (p4 4) with 256. unfold a. ring.
  - pose proof (row_constants.PE_exact n) as E. cbv zeta in E. unfold mergeValue,PEof. fold a in E|-*. lia.
Qed.
Lemma merge_floor n (HS:RegA n) r : 0 <= r ->
 p4 (PEof n) <
 mergeValue n r.
Proof.
 intro R. destruct (bill_form n HS r) as (A & P & Q & E & F). cbv zeta in *. rewrite E. set (a:=p4 n) in *.
 pose proof (Z.mul_nonneg_nonneg a r ltac:(lia) R). pose proof (Z.mul_nonneg_nonneg a _ ltac:(lia) P). pose proof (Z.mul_nonneg_nonneg a a ltac:(lia) ltac:(lia)). lia.
Qed.
(* The upper bound for every price r, in units of the width. *)
Lemma bill_below n (HS:RegA n) r t : 15*(12*Z.of_nat n+16+4*r)<t*p4 n ->
 120*mergeValue n r < (t+128) * p4 (PEof n).
Proof.
 intro R. destruct (bill_form n HS r) as (A & P & Q & E & F). cbv zeta in *. rewrite E. set (a:=p4 n) in *.
 pose proof (Z.mul_le_mono_nonneg_l (15*(12*Z.of_nat n+16+4*r)) (t*a-1) a ltac:(lia) ltac:(lia)). lia.
Qed.
End price_charge.
