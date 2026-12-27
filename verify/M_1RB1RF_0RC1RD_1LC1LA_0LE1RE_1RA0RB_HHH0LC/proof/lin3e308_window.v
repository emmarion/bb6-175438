From L3 Require Import e184_to_e227_upper e227_to_e335_child e83_to_e89_tokj.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3e35_kap.
Import lin3e259_block lin3e228_loop lin3e224_margin lin3e224_class lin3e221_next lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem window_clock ka A Q j : 2<=A ->
 (window ka (indexAt A Q) (waitingAt A Q) j <->
  largeExp ka (indexAt A Q) (waitingAt A Q) /\ 2<=j /\
  (72*Z.of_nat A + 36*Z.of_nat (Q+j) + 2*Z.of_nat ka + 27 <= pK ka)%Z).
Proof.
 intros H. unfold window. apply and_iff_compat_l, and_iff_compat_l. unfold margin, smallIndex, indexAt, pairsAt, waitingAt. lia.
Qed.
Lemma five_clock : pK 5 = 7847%Z.
Proof. unfold pK. rewrite P0K_5. vm_compute. reflexivity. Qed.
