From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e573_order lin3e579_age lin3e579_speed lin3e270_range lin3e35_kap lin3e581_range lin3e581_tests lin3e584_row lin3e584_plan.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition needTests k z m :=
 let d:=profile k z in let r:=amount k z in let i:=rowIndex z in
 priceRange d r m /\
 (speed (S i)<S (childH k i) ->
   earlyOnly d r m (speed (S i)) (span k i) (childH k i)).
Definition initialCredit k z :=
 let d:=profile k z in let r:=amount k z in
 (0<=capital d r)%Z /\ (S (dh d)<=speed (rowIndex z)*3 -> enoughAge d r 0).
Theorem tests_exact k z m :
 60<=k -> z<=k -> initialCredit k z ->
 (fundedTests (profile k z) (amount k z) m <-> needTests k z m).
Proof.
 intros K H [B F]. destruct (profile_ok k z K H) as [D R].
 destruct (profile_width k z K H) as (J & U & _).
 assert (L:2*S (span k (rowIndex z))<=PbK k) by (unfold childH in J;lia).
 assert (I0:2<=rowIndex z) by (unfold rowIndex;lia).
 pose proof (funded_iff k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0 (amount k z) m
    ltac:(lia) I0 U L J D R B) as T.
 fold (profile k z) in T.
 split.
 - intro A. destruct (proj1 T A) as [P E]. exact (conj P (fun _=>E)).
 - intros [P E]. destruct (lt_dec (speed (S (rowIndex z))) (S (childH k (rowIndex z)))) as [G|G].
   + exact (proj2 T (conj P (E G))).
   + assert (A:S (dh (profile k z))<=speed (rowIndex z)*3).
     { change (S (span k (rowIndex z))<=speed (rowIndex z)*3).
       unfold speed,childH in G. rewrite Nat.pow_succ_r in G by lia. unfold speed. lia. }
     exact (proj2 (mature_tests k (rowIndex z) (rowClass z) (span k (rowIndex z)) 0 0 0
       (amount k z) m ltac:(lia) I0 U L J D R B (F A) ltac:(lia)) P).
Qed.
