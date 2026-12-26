From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From Coq Require Import Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma odd_cancel (q x : Z) (k : nat) : Z.odd q = true -> (q * x) mod 4 ^ Z.of_nat k = 0 -> x mod 4 ^ Z.of_nat k = 0.
Proof.
  intros Hq H.
  assert (H4 : 0 < 4 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  apply Z.mod_divide in H; [|lia]. apply Z.mod_divide; [lia|].
  apply (Znumtheory.Gauss _ q); [exact H|].
  replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia.
  apply Znumtheory.rel_prime_sym. apply Zpow_facts.rel_prime_Zpower_r; [lia|].
  apply Znumtheory.rel_prime_sym. apply Znumtheory.prime_rel_prime; [exact Znumtheory.prime_2|].
  intros [t Et]. rewrite Et in Hq. rewrite Z.odd_mul in Hq. cbn in Hq. rewrite andb_false_r in Hq. discriminate.
Qed.
