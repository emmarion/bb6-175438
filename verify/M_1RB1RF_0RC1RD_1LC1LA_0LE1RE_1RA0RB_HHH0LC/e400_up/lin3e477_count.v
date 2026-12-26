From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e137_cnt.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem pair_selected m irr :
 Nat.even (cntA m irr) =
 (if Bool.eqb (Nat.even m) irr then negb (Nat.odd (hf m)) else Nat.odd (hf m)).
Proof.
 unfold cntA. rewrite <-kL_par. pose proof (kL_ge m).
 destruct (Nat.even m),irr;cbn [Bool.eqb];try reflexivity.
 - replace (kL m) with (S (kL m-1)) at 2 by lia.
   rewrite Nat.even_succ. unfold Nat.odd. now rewrite Bool.negb_involutive.
 - apply Nat.even_succ.
Qed.
