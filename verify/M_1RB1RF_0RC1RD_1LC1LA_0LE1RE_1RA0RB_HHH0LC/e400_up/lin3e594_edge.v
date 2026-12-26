From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e41_tow lin3e530_ledger lin3e573_order lin3e587_edge lin3e587_inside lin3e594_prefix.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma previous_saved d r u j :
 LvD d -> (0<=capital d r)%Z -> inRange d r (u-1) -> j<=u/2 -> records d r u j.
Proof.
 intros D B W J. unfold records,saved,ledger,tagged. rewrite Forall_map,Forall_forall.
 intros i I. apply in_seq in I.
 apply (mark_in_range d r (u-1) (u-1) i D B W (le_n _)).
 pose proof (Nat.div_mod (u-1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-1) 2 ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
