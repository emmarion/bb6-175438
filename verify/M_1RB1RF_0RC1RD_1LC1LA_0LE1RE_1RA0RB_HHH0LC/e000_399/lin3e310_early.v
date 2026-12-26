From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e224_class lin3e259_block lin3e308_window lin3e228_loop lin3e259_index lin3e35_hcr lin3e92_crossz.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_base ka : 5<=ka -> (3700+2*Z.of_nat ka<=pK ka)%Z.
Proof.
 intro K. induction K as [|k K IH].
 - rewrite five_clock. lia.
 - rewrite !pK_l in *.
   pose proof (lK_Z k ltac:(lia)) as A. pose proof (lK_Z (S k) ltac:(lia)) as B.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia. lia.
Qed.
Theorem early_room ka A Q a :
 5<=ka -> 2<=A -> largeExp ka (indexAt A Q) (waitingAt A Q) ->
 markerAt A (Q+a)<49 ->
 window ka (indexAt A Q) (waitingAt A Q) (a+2).
Proof.
 intros K B E M. rewrite window_clock by exact B. split;[exact E|].
 split;[lia|]. unfold markerAt in M.
 pose proof (Nat.div_mod (Q+a+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (Q+a+1) 2 ltac:(lia)).
 pose proof (early_base _ K). lia.
Qed.
