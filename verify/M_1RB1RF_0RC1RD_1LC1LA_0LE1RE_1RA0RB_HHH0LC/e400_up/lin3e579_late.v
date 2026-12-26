From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e573_order lin3e579_age lin3e522_pattern lin3e573_scan lin3e42_fast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma aligned_tests d r m u :
 LvD d -> dent d=false -> RegA (dP d) -> (0<=capital d r)%Z ->
 priceRange d r m -> u<=maxAge m -> alignedScan d r u ->
 individualTests d r u.
Proof.
 intros D H R B F U A.
 pose proof (valid_mark d r m u 0 D B F U (Nat.le_0_l _)) as Lo.
 pose proof (valid_mark d r m u (u/2) D B F U (le_n _)) as Hi.
 pose proof (fun j J=>valid_mark d r m u j D B F U J) as V.
 destruct D as (_ & _ & Cl & L & Land & _ & E & W & G & D0 & Hi0 & _ & _ & _ & Y).
 rewrite H in W. split.
 - intros j J. exact (Land _ (A j J) (V j J)).
 - assert (P:4<=dP d) by (pose proof (proj1 (proj1 R));lia).
   pose proof (A _ (le_n _)) as X.
   exact (any_pattern (dP d) P _ _ eq_refl E G (dcl d) (dk0 d) (dh d) (dc d)
     (valueAt d r u (u/2)) Cl ltac:(lia) (Land _ X Hi) Y ltac:(lia) X W).
Qed.
