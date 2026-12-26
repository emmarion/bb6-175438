(* lin3xe3_sanity: two refusals.  (1) the upper edge test of the token slot, at 148, is false at 8.655825 (the test as used, 8.655975, is true): the margin is thin and real.
   (2) the whole test refuses the root kind of level 148 when its root date is off by one. *)
From Coq Require Import ZArith.
From L3 Require lin3xe4_miss.
From L3 Require Import lin3y03_num.
Local Open Scope Z_scope.
Definition date := 26386570794771256569088930271392695809642062586184833317310890788762388962778786352235031.
Lemma edge_true : lin3xe4_miss.fineP 148 date (topL date) 10000 346239=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma edge_refused : lin3xe4_miss.fineP 148 date (topL date) 10000 346233=false. Proof. vm_cast_no_check (eq_refl false). Qed.
Lemma date_refused : lin3xe4_miss.missT 148 (date+1)=false. Proof. vm_cast_no_check (eq_refl false). Qed.
