(* The regular register sizes, those whose words have only a few known digits, and the costs of a row at such a size. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require price_register register_jump size_costs size_level word_value child_cost mass_growth row_ascent.
From L3 Require Import row_visit register_size.

Module size_regular.
Import size_level.
Local Open Scope Z_scope.
Notation L6K ka := (6 * register_jump.LpN (PK ka))%N.

End size_regular.

Module row_constants.
Import price_register row_visit size_costs.
Local Open Scope Z_scope.
Lemma p4_lin n : (5 <= n)%nat -> 100 * Z.of_nat n <= p4 n.
Proof. intro H. destruct (word_value.line_below 100 0 5 n ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) H) as [_ L]. lia. Qed.
(* Both as polynomials in 4^n and n. *)
Theorem PE_exact n : let a:=p4 n in
 15*PEc n=4096*(a*a)+5760*(Z.of_nat n*a)+7680*a-120*Z.of_nat n-436.
Proof.
 intro a. unfold PEc. pose proof (fall_early.exitV_15 n (S n) (24*p4 n-12*Z.of_nat n-16)) as E.
 change (S (S n+n)) with (2+(n+n))%nat in E. rewrite !p4plus in E. fold a in E |- *. change (p4 2) with 16 in E. lia.
Qed.
Theorem OG_exact n : let a:=p4 n in
 15*OGc n=4096*(a*a)+5760*(Z.of_nat n*a)+7840*a+45*Z.of_nat n+154.
Proof. intro a. pose proof (PE_exact n) as C. cbv zeta in C. pose proof (L_A n) as L. unfold OGc,a. lia. Qed.
Section RegOG.
Variable n : nat.
Hypothesis HR : RegSz n.
Let Hn : (N.to_nat 976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Theorem price_limits : let a:=p4 n in
 200*(a*a)<=PEc n<=1024*(a*a) /\ 273*(a*a)<=OGc n<=1024*(a*a).
Proof.
 intro a. pose proof (PE_exact n) as E. pose proof (OG_exact n) as O. cbv zeta in E,O. pose proof (A_big _ HR) as B. fold a in E,O,B. clearbody a.
 assert (0<=3*(Z.of_nat n*a)<=a*a) by (clear - B;nia). lia.
Qed.
(* The costs of a row: a return and a toll are not negative, and together
   they stay below the constant of the token that a merge returns. *)
Theorem costs_R : let U:=price_register.tollL n in
 0<=KR n /\ 0<=U /\ KR n+U+4104<=OGc n.
Proof.
 intro U. pose proof (KR_R _ HR). pose proof (UK_R _ HR) as V. fold U in V.
 pose proof (L_A n) as L. pose proof (A_big n HR) as A. pose proof price_limits as G.
 lia.
Qed.
End RegOG.
End row_constants.

Module size_regular_level.
Import size_level size_costs.
Local Open Scope Z_scope.
Definition c2z (ka : nat) : Z := - (397 * p4 ka + Z.of_N (lK ka) + 8).
Lemma P_u ka : (3 <= ka)%nat -> 3 * Z.of_nat (PK ka) = 46 * p4 ka - 16.
Proof. intro K. pose proof (uK_l ka ltac:(lia) : (p4 ka = _)%Z). unfold PK, P0K. lia. Qed.
End size_regular_level.
