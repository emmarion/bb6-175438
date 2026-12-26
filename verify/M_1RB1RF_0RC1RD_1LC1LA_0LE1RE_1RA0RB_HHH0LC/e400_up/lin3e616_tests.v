From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e570_row lin3e573_scan lin3e42_fast lin3e572_depth lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e615_top lin3e616_late lin3e572_step lin3e583_depth lin3e616_early lin3e616_small lin3e616_large.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma raw_tests I d r n p f s t :
 routeLink I (rowDataOf d r n p) (rowDataOf f s 1 t) ->
 RegA (dP f) -> rowFund f s 0 -> nextTests d r.
Proof.
 intros ((Eq & _ & _) & Base & _ & R & S0 & H & A & F & B & J & Cap) RF Child.
 split;[exact B|]. exists f. split;[exact Eq|]. split;[exact RF|].
 change (s=nextBase d r) in Base. rewrite Base in Child. exact (proj1 (lone_funded _ _) Child).
Qed.
Lemma link_tests k : 7<=k -> localLink k -> rowFund (profile k 1) (amount k 1) 0 -> testsAt k.
Proof.
 intros K L Child.
 exact (raw_tests (altitude k 1+3) (profile k 0) (amount k 0) 13 (altitude k 0)
    (profile k 1) (amount k 1) (altitude k 1) L (regA_PL k 5 ltac:(lia)) Child).
Qed.
Theorem tests_unconditional k : 7<=k -> testsAt k.
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (le_dec 60 k) as [W|W].
 - pose proof (late_link k x y W X Y) as L.
   exact (link_tests k K L (large_fund k x y W X Y L)).
 - assert (H:k<60) by lia. pose proof (early_link k x y K H X Y) as L.
   exact (link_tests k K L (small_fund k x y K H X Y L)).
Qed.
