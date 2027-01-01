(* The cells of a word, and the constant of a size. *)
From L3 Require word_top word_value.
Import register_round register_jump word_block.
From Coq Require Import List Lia ZArith NArith.
Local Open Scope nat_scope.
Lemma dg_len' w : length (dg w) = 2 * length w.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Lemma dsum_app A B : dsum (A ++ B) = dsum A + dsum B.
Proof. induction A as [|a A IH]; [reflexivity|]. cbn [app dsum]. rewrite IH. lia. Qed.
Lemma dsum_dg w : N.of_nat (dsum (dg w)) = cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg cellsW]. rewrite dsum_app, Nat2N.inj_add, IH. destruct x; cbn; lia.
Qed.
(* THE CONSTANT OF A SIZE. A register of size P whose gap is more than Tthr P short of its life keeps its size at a marker.
   Every other constant of a level is linear in Tthr P and Tthr (S P), and Tthr P itself counts the cells of one word. *)
Definition k1 : nat -> Z := word_top.kapZ 1.
Definition Tthr (P : nat) : Z := (2 * Z.of_nat P + 2 + k1 P)%Z.
