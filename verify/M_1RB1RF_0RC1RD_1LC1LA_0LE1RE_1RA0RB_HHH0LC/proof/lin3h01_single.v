From L3 Require Import e137_to_e293_walk.
From Coq Require Import Arith Lia Bool.
Import lin3e137_cnt.
Local Open Scope nat_scope.
Unset Lia Cache.
Lemma irr_less m : cntA m false=S (cntA m true).
Proof.
 unfold cntA. pose proof (kL_ge m). destruct (Nat.even m);lia.
Qed.
