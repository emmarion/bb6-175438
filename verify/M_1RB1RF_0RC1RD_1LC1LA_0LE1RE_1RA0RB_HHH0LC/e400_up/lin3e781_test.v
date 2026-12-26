From Coq Require Import Arith Lia.
From L3 Require Import lin3e41_tow lin3e270_range lin3e579_speed lin3e584_row lin3e585_origin lin3e780_marker lin3e781_fields lin3e781_domain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition priorAligned k z := k+2*z+21<=256*2^z.
Theorem prior_size k z : fitsPrior k z <-> priorAligned k z.
Proof.
 unfold fitsPrior,priorAligned,idx,digits.
 change (dh (profile k (S z))) with (span k (rowIndex (S z))).
 unfold span,rowIndex,speed. rewrite !Nat.pow_succ_r by lia. lia.
Qed.
Lemma cap_aligned k z : k=z+6 -> priorAligned k z.
Proof.
 intros ->. unfold priorAligned. induction z as [|z IH].
 - cbn. lia.
 - rewrite Nat.pow_succ_r by lia. lia.
Qed.
Lemma prior_guard k z :
 7<=k -> z+6<=k -> (priorAligned k z \/ priorTest k z) -> firstAdmission k z.
Proof.
 intros K L [A|B].
 - exact (prior_admtted k z K L (proj2 (prior_size k z) A)).
 - exact (proj2 (admission_iff k z K L) B).
Qed.
