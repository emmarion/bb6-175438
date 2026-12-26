From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e221_loop lin3h17_e546_gate lin3h17_limit lin3h43_window.
Lemma win_sig : {f:nat -> nat | (forall ka, 811<=f ka) /\
 (forall ka Q, 6<=ka -> Q<=f ka -> @lin3h17_e546_gate.rootLimit true ka Q) /\ f 9=nineW}.
Proof.
 exists (fun ka => if ka =? 9 then nineW else 811).
 assert (N:811<=nineW) by (pose proof nineW_val;lia).
 split;[|split].
 - intro ka. destruct (ka =? 9);[exact N|apply le_n].
 - intros ka Q K H. destruct (ka =? 9) eqn:E.
   + apply Nat.eqb_eq in E. subst ka. exact (nine_window Q H).
   + exact (origin_small ka Q K H).
 - reflexivity.
Qed.
Definition winN : nat -> nat := proj1_sig win_sig.
Lemma winN_nine : winN 9=nineW.
Proof. exact (proj2 (proj2 (proj2_sig win_sig))). Qed.
Lemma winN_val : Z.of_nat (winN 9)=54312%Z.
Proof. rewrite winN_nine. exact nineW_val. Qed.
Global Opaque winN.
Lemma win_level : winN (level 5)=winN 9.
Proof. reflexivity. Qed.
Lemma win_level_val : Z.of_nat (winN (level 5))=54312%Z.
Proof. exact winN_val. Qed.
