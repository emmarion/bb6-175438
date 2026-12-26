From L3 Require lin3e20_zone lin3e27_geo lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_fin lin3e566_weight lin3e586_orbit lin3e588_cost lin3e641_early lin3e641_rate lin3e641_seed lin3e641_shift lin3e644_floor.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e40_w4 lin3e41_fin lin3e20_zone lin3e38_lvl lin3e39_inst lin3e566_weight lin3e586_orbit lin3e588_cost lin3e641_seed lin3e641_rate lin3e641_shift lin3e641_early lin3e644_floor.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT childWeight lin3e566_law.thirdBase.
Definition priced k i a (b:account) :=
 sizeR b=PL k (S i) /\ scaleR b=lamT i /\ offsetR b=kapT k i /\
 (vL (lamT i) (kapT k i) (9*Z.of_nat (PL k (S i))+111)<=totalR b)%Z /\
 covers k i (totalR b) (bound_age a).
Lemma next_price k i a V : 7<=k ->
 covers k i V (bound_age (S a)) ->
 priced k (S i) a
  (accountOf (Pnx (PL k (S i))) (lamT (S i)) (kapT k (S i))
    (childWeight (PL k (S i)) (lamT i) V)).
Proof.
 intros K H. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[|exact (covers_regular k i V a H)].
 eapply Z.le_trans;[exact (any_floor k i V 5 ltac:(lia) (proj1 H) (or_intror eq_refl))|].
 exact (proj2 (first_two (lamT i) (PL k (S i)) V 5 (lamT_ge i) (proj1 H) (or_intror eq_refl))).
Qed.
Lemma all_prices k z a : 7<=k -> z+a+6=k ->
 priced k (z+3) a (accountAt k z).
Proof.
 intro K. revert a. induction z as [|z IH];intros a E.
 - destruct a as [|b];[lia|]. exact (next_price k 2 (S b) _ K (third_credit k b ltac:(lia))).
 - destruct (IH (S a) ltac:(lia)) as (P & L & C & _ & B).
   change (priced k (S (z+3)) a (advanceRow (accountAt k z))).
   unfold advanceRow. rewrite P,L,C,<-lamT_S,<-kapT_S. exact (next_price k (z+3) a _ K B).
Qed.
Theorem price_safe k z a h : 7<=k -> z+a+6=k ->
 h<=S (bound_age a) -> sectionCost (accountAt k z) h.
Proof.
 intros K E U. destruct (all_prices k z a K E) as (P & L & C & F & B).
 unfold sectionCost. rewrite P,L,C. split;[exact F|].
 exact (covered_price k (z+3) _ _ (h-1) ltac:(lia) B ltac:(lia)).
Qed.
