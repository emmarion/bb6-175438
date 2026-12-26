From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e565_seed lin3e565_tail.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition requests h t := Nat.iter t thirdLength h.
Lemma lift_count z h :
 requests (Nat.iter z thirdDate h) z=h.
Proof.
 unfold requests. induction z as [|z IH];[reflexivity|].
 assert (E:forall a,thirdLength (thirdDate a)=a).
 { intro a. unfold thirdLength,thirdDate. symmetry. apply (Nat.div_unique _ _ _ 0);lia. }
 change (Nat.iter (S z) thirdLength (thirdDate (Nat.iter z thirdDate h))=h).
 replace (Nat.iter (S z) thirdLength (thirdDate (Nat.iter z thirdDate h))) with
   (Nat.iter z thirdLength (thirdLength (thirdDate (Nat.iter z thirdDate h)))).
 - rewrite E. exact IH.
 - generalize (thirdDate (Nat.iter z thirdDate h)). intro v. clear.
   induction z as [|z IH];[reflexivity|exact (f_equal thirdLength IH)].
Qed.
