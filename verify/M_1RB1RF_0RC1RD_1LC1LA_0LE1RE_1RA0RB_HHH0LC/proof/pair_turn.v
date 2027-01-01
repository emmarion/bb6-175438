(* A pair is popped, its child is started, and the token of the child is known from its fee and value. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent child_cost child_lives list_read machine_rules price_register register_jump size_costs size_level token_formula
 token_window.
From L3 Require Import row_visit register_size.
Import ListNotations.

Import register_jump size_level price_register size_costs child_behind_parent List list_read row_visit token_formula machine_rules.
Local Open Scope Z_scope.
Notation remT := token_formula.remT.
Lemma tok_div3 ka i j : 3 * remT ka i j = KR (PK ka) + 6 - tokJ ka i j.
Proof. unfold tokJ. lia. Qed.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Local Notation P0 := (P0K ka).
(* The value of the child that visit i leaves in front of the register of visit i+1. *)
Lemma child_value i : fits ka (S i) -> let Q := 29 * GK ka i + 2 * dK ka - 3 * pK ka - 11 in
  3 <= Q /\ 2 * Q <= 5 * p4 (S P0).
Proof.
  intros F Q. rewrite <- Nat.add_1_r in F. pose proof (GK_room ka i 1 Hk F) as R. cbv zeta in R. change (16 ^ Z.of_nat 1) with 16 in R.
  pose proof (lZ ka Hk). pose proof (A_u ka). pose proof (GK_low ka Hk i). pose proof (uK_l ka ltac:(lia)). pose proof (pK_l ka). unfold Q, dK. rewrite A_square.
  pose proof (Z.mul_le_mono_nonneg_r 1000 (2 ^ pK ka) (2 ^ pK ka) ltac:(lia) ltac:(lia)). split; lia.
Qed.
(* A pair is popped and its child started. The child brings what its gap leaves of the fee of the pair, and the first token of its list. The gap
   must hold the cells in which the child settles; an amount from 0 on always does. *)
Theorem pair_turn i : fits ka (S i) -> 6 <= tok1 ka i /\ forall v r l R, r = v - 2 - room_at ka i - pairFee ka i ->
  0 <= r \/ 22 * Z.of_nat (PK ka) + 52 <= v - 2 - room_at ka i ->
  exists c, ready (residual ka i 2 l) ([S0]^^(Z.to_nat (v - 2)) *> R) -[tm]->+ c /\ brings (PK ka) r (Z.to_N (tok1 ka i)) l R c.
Proof.
  intro F. set (P := P0K ka). destruct (child_value i F) as [Q0 Q5]. fold P in Q5. pose proof (GK_S ka i) as Gi. pose proof (GK_low ka Hk i) as Low. pose proof (P0_ge ka Hk) as P9. fold P in P9.
  pose proof (strength_low ka i Hk) as Lo. assert (Q : PbK ka = S P) by reflexivity. pose proof (four_pos (S P)) as PP.
  set (G := (3 * Z.to_nat (GK ka i) + 9 * P + 29)%nat).
  pose proof (list_wake ka (S i) Hk F) as M. fold P in M. rewrite Q in M. unfold strength in M. fold P in M.
  unfold pK in *. fold P in Q0, Q5.
  destruct (child_lives.leaves_child P _ _ _ (N.of_nat G) ltac:(lia) M) as (F0 & T6 & Child);
    [unfold strength in Lo; fold P in Lo; unfold G in *; lia..|].
  match type of Child with context [childPrice P ?y] => replace y with (price_at ka i) in * by (unfold price_at, pK, G; fold P; lia) end.
  match type of T6 with context [childToken P ?a _] => replace a with (3 * (16 * GK ka i + dK ka) + 9 * pK ka + 31) in * by (unfold pK; fold P; lia) end.
  fold (tok1 ka i) in T6, Child. set (f := childPrice P (price_at ka i)) in *.
  split; [exact T6|]. intros v r l Z Er Room. unfold pairFee in Er. fold P f in Er.
  assert (Pf : child_cost.parentFee P = 8 * Z.of_N (LpN P) + 3 * Z.of_nat P + 21)
    by exact (child_cost.parentFee_R P ltac:(lia) (proj1 (proj2 (size_level.P0K_words ka ltac:(lia)))) (size_costs.regP ka Hk)).
  set (g := Z.to_nat (v - 2 - 2 * GK ka i - 9 * Z.of_nat P - 25)). replace (2 * P + 2)%nat with (PK ka) in Child by (unfold PK, P; lia).
  assert (Eg : Z.of_nat g = v - 2 - 2 * GK ka i - 9 * Z.of_nat P - 25) by (unfold g; unfold room_at, pK in *; fold P in Er, Room; unfold PK in Room; fold P in Room; clear - F0 Er Room; lia).
  assert (R1 : Z.of_nat g - child_cost.parentFee P - f = r) by (unfold room_at, pK in Er; fold P in Er; clear - Er Eg Pf; lia).
  specialize (Child g). cbv zeta in Child. rewrite R1 in Child.
  destruct (Child ltac:(destruct Room as [Rm|Rm]; [left; exact Rm|right; unfold room_at, pK in Rm; fold P in Rm; clear - Eg Rm Pf; lia]) l Z) as (c & Run & B).
  exists c. split; [|exact B]. replace (Z.to_nat (v - 2)) with (2 * Z.to_nat (GK ka i) + 9 * P + 25 + g)%nat by (clear - Eg Low; lia).
  eapply progress_trans; [exact (list_ends ka i _ Hk ltac:(unfold fits in *; lia) _ Z)|]. fold P G. cbv beta in Run. rewrite Nat2N.id in Run. exact Run.
Qed.
Definition expOK (i j : nat) : Prop := 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
End K.
Lemma tok1_ge ka i : (3 <= ka)%nat -> list_read.fits ka (S i) -> 6 <= tok1 ka i.
Proof. intros K F. exact (proj1 (pair_turn ka K i F)). Qed.
