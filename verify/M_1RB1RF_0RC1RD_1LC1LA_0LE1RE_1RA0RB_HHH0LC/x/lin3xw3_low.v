(* lin3xw3_low (stage lin3xw3): EVERY ROW DATE IS AT LEAST 49, every level k >= 7 (k = z+7), every row j = 0 .. k-5.
   The top row is at least 49 (lin3v06_grow.top_age: the price of the top row stays under its ceiling to date 48);
   a row's date is at most thirdLength of the date below it (lin3xs7_true.row_deadline), so the row below is at least 4*49+9.
   This removes the disjunct  rU k j < 13  of lin3xv6_kind.row_low, for every k, with no further premise. *)
From L3 Require lin3xs7_true lin3xu0_row lin3v06_grow lin3e565_tail.
From Coq Require Import Arith Lia.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation thirdLength := lin3e565_tail.thirdLength.

(* the row index j+2 is lin3v06_grow's topAge k j *)
Lemma top_is k j : lin3v06_grow.topAge k j=rU k (2+j).
Proof. destruct j as [|i];reflexivity. Qed.

(* a row is at least 4 n + 9 when the row above it is at least n (n >= 1) *)
Lemma below_room k j n : 1<=n -> n<=rU k (S j) -> 4*n+9<=rU k j.
Proof.
 intros N H. pose proof (lin3xs7_true.row_deadline k j) as D. change (lin3xs7_true.rowN k (S j)) with (rU k (S j)) in D.
 change (lin3xs7_true.rowN k j) with (rU k j) in D. unfold thirdLength in D.
 assert (A:n<=(rU k j-9)/4) by lia. assert (B:4*n<=4*((rU k j-9)/4)) by lia.
 pose proof (Nat.mul_div_le (rU k j-9) 4). lia.
Qed.

Theorem top_floor k z : k=z+7 -> 49<=rU k (k-5).
Proof.
 intro K. pose proof (lin3v06_grow.top_age k z K) as T. rewrite top_is in T. replace (k-5) with (2+z) by lia. exact T.
Qed.

(* every row from the top down: at least 49 *)
Theorem date_floor k z j : k=z+7 -> j+5<=k -> 49<=rU k j.
Proof.
 intros K J. assert (G:forall i,i<=k-5 -> 49<=rU k (k-5-i)).
 { intro i. induction i as [|i IH];intro I.
   - rewrite Nat.sub_0_r. exact (top_floor k z K).
   - specialize (IH ltac:(lia)). replace (k-5-i) with (S (k-5-S i)) in IH by lia.
     pose proof (below_room k (k-5-S i) 49 ltac:(lia) IH). lia. }
 replace j with (k-5-(k-5-j)) by lia. apply G. lia.
Qed.

(* the first disjunct of row_low never holds *)
Theorem no_low13 k z j : k=z+7 -> j+5<=k -> ~rU k j<13.
Proof. intros K J L. pose proof (date_floor k z j K J). lia. Qed.
