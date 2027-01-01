(* The room that an overflowed parent of size P takes from its child: the cells of the sweep over it, and the toll. *)
From L3 Require word_value size_costs.
From L3 Require Import child_collision.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require child_behind_parent register_jump size_level.
Import child_behind_parent register_jump child_collision_stack size_level size_costs.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Local Open Scope Z_scope.
Lemma debc_gen P : (1 <= P)%nat -> Z.of_nat (debc P) = 3 + Z.of_N (kapG 3 P) - Z.of_N (kapG 2 P).
Proof.
  intro HP. pose proof (word_value.Lp_ge5 P HP) as L5.
  unfold kapG. rewrite (top_blk 3), (top_blk 2).
  destruct (child7_plain P HP) as (e & He & E). unfold debc. rewrite E.
  destruct (word_value.rnd_law _ _ _ _ He) as (_ & _ & C). cbn [word_value.b2n] in C.
  destruct C as [(-> & _ & C)|(-> & _ & C)]; lia.
Qed.
(* Each of the two parts needs two digit sums of P. In the room only one is left, *)
Theorem room_sum P : (1 <= P)%nat -> Z.of_nat (debc P) + U16 P = 8 * Z.of_N (LpN P) - 2 * Z.of_nat P + 5 - Z.of_N (kapG 2 P).
Proof. intro H. rewrite (debc_gen P H), (U16_gen P). lia. Qed.
(* and with the constant of the next size none. *)
Theorem room_next P : (1 <= P)%nat -> Z.of_nat (debc P) + U16 P + word_cell_count.Tthr (S P) = 2 * Z.of_N (LpN (S P)) + 8.
Proof.
  intro H. rewrite (room_sum P H). unfold word_cell_count.Tthr, word_cell_count.k1. pose proof (LpN_lin P) as L. assert (E : kapG 1 (S P) = (1 + kapG 2 P)%N) by exact (kapG_split P 1 1 ltac:(lia)).
  rewrite word_top.kapZ_eq, E, word_block.LpN_S. lia.
Qed.
Theorem debc_K ka : (3 <= ka)%nat -> debc (P0K ka) = 4%nat.
Proof. intro K. destruct (P0K_words ka ltac:(lia)) as (_ & A & B). pose proof (debc_gen (P0K ka) ltac:(unfold P0K; lia)). lia. Qed.
(* THE FEE OF THE PARENT: the sweep and the toll, less the price at which the register of the child would bring the amount 0.
   A child brings its gap less this fee and its own price (child_lives.leaves_child). *)
Definition parentFee P := Z.of_nat (debc P) + U16 P - row_visit.priceOf (2 * P + 2) 0.
Lemma parentFee_nonneg P : 0 <= parentFee P.
Proof. unfold parentFee. rewrite priceOf_gen. pose proof (U16_nonneg P). lia. Qed.
(* At the sizes of the rows and of the pairs no digit sum is left in it. *)
Theorem parentFee_R P : (1 <= P)%nat -> kapG 2 P = N.of_nat P -> RegSz (2 * P + 2) -> parentFee P = 8 * Z.of_N (LpN P) + 3 * Z.of_nat P + 21.
Proof. intros H K R. unfold parentFee. rewrite (room_sum P H), (priceOf_R _ R), K. lia. Qed.
