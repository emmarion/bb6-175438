(* The child of an overflowed parent: its run, its cells, and the value and counter with which it leaves. *)
From L3 Require register_climb register_cost sweep_round price_register register_head train_left.
From L3 Require Import child_collision word_block register_size.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require digit_pass register_round register_jump.
Import sweep_round register_round digit_pass register_jump.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Local Open Scope Z_scope.
Import child_collision child_collision_stack.
(* The number of cells swept from an overflowed parent of width S P
   by the register that runs out in front of it. *)
Definition debc (P : nat) : nat := match sweep [] (dg (WP (S P)) ++ [0%nat]) tE with Some (_, _, c) => c | None => O end.
Lemma debc_eq P : (1 <= P)%nat -> sweep [] (dg (WP (S P)) ++ [0%nat]) tE = Some ((2 :: 0 :: dg (wFresh P) ++ [0])%nat, tE, debc P).
Proof. intro H. destruct (child7_plain P H) as (e & _ & E). unfold debc. rewrite E. reflexivity. Qed.
Definition FF (P : nat) : Z := p4 (P + 2).
Lemma FF_LpN P : FF P = 3 * Z.of_N (LpN (S P)) + 1.
Proof. unfold FF. rewrite (LpN_Z (S P)). replace (P + 2)%nat with (S (S P)) by lia. ring. Qed.
(* THE PRICE OF A CHILD is linear in the value y with which it meets its overflowed parent of size P, and the division has no rest. The token that
   it sends back counts its price and the row a that the parent alone would leave (child_lives.leaves_child). Every child of the proof has these
   two numbers: the child of a merge (merge_fee), of a pair (token_formula) and of a level of the counter (counter_table). *)
Definition childPrice P y := (22 * FF P * FF P - 30 * FF P * y - 142) / 15.
Definition childToken P a y := childPrice P y - y + a + 2 * Z.of_N (LpN (S P)) + 9.
Lemma child_price P y : 15 * childPrice P y = 22 * FF P * FF P - 30 * FF P * y - 142.
Proof.
  assert (E : exists a, FF P = 15 * a + 1 \/ FF P = 15 * a + 4).
  { unfold FF. induction (P + 2)%nat as [|n (a & E)]; [exists 0; left; reflexivity|]. rewrite fourS.
    destruct E as [E|E]; rewrite E; [exists (4 * a)|exists (4 * a + 1)]; lia. }
  unfold childPrice. destruct E as (a & [E|E]); rewrite E.
  - replace (_ - 142) with ((330 * a * a + 44 * a - 8 - 2 * (15 * a + 1) * y) * 15) by ring. rewrite Z.div_mul by lia. ring.
  - replace (_ - 142) with ((330 * a * a + 176 * a + 14 - 2 * (15 * a + 4) * y) * 15) by ring. rewrite Z.div_mul by lia. ring.
Qed.
(* What the overflowed parent costs its child besides the cells swept. *)
Definition U16 (P : nat) : Z := price_register.tollL P + 4.
Lemma U16_nonneg P : 4 <= U16 P.
Proof.
  unfold U16. pose proof (price_register.toll_nonneg P). lia.
Qed.
Lemma WOv_D7 Pb X : register_cost.WOv Pb *> X = D7 (Vpl Pb) (tc tE *> X).
Proof. unfold D7, register_cost.WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. Qed.
