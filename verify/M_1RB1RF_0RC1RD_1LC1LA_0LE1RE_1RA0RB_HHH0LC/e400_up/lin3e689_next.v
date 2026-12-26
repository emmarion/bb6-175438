From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e566_weight lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e93_sweep lin3e572_step lin3e570_ready lin3e521_scale lin3e619_short lin3e570_row lin3e229_hit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rowPrice childClock profile amount hitY hitValue.
From L3 Require Import lin3e614_gate lin3e572_step lin3e566_weight.
Local Open Scope nat_scope.
Local Transparent childClock amount.
From L3 Require Import lin3e686_pay lin3e688_leaf lin3e688_credit lin3e687_range lin3e689_arm lin3e621_exit lin3e686_room lin3e597_cut lin3e570_row lin3e93_sweep.
Local Open Scope nat_scope.
Lemma clock_child k z : rowClock k z=rowIn (profile k (S z)) (amount k (S z)).
Proof.
 destruct (profile_next k z) as (_ & D & E).
 unfold rowClock,rowIn,childClock,childTerm. rewrite D,E.
 change (amount k (S z)) with (nextBase (profile k z) (amount k z)).
 reflexivity.
Qed.
Definition atPrice k z := rowPrice (profile k (S z)) (amount k (S z)) 2.
Theorem ready_at_depth k z bare q gd v x :
 let d:=profile k (S z) in let P:=dP d in let g:=rowClock k z in
 7<=k -> z+7<=k -> firstPrice k x -> fitsDepth k z bare q gd ->
 exitBand q (altitude k (S z)) v ->
 armed d (sendAt k z v) (g 0) (g 1) (g 2) (atPrice k z) /\
 (4*hitY P (g 0%nat) (g 1%nat) (atPrice k z)<=p4 (2*S P+2))%Z /\
 spacing P (altitude k (S z)).
Proof.
 intros d P g K L X G B.
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (caller_data k x y z K X Y L) as (_ & _ & _ & T).
 destruct (positive_row k (S z) K ltac:(lia)) as (V & D & _).
 assert (R:RegA (dP (profile k z))) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 destruct (wide_row_gate _ _ _ v _ R (proj1 (profile_next k z)) D V (T 0 ltac:(lia))
     (proj1 (paid_band k z bare q gd v K L G B))) as (_ & Seed & _).
 destruct (arm_at_depth k (S z) (sendAt k z v) K ltac:(lia) ltac:(lia) Seed) as [A H].
 unfold g. rewrite clock_child. exact (conj A (conj H (proj1 (reserve_space k (S z) K ltac:(lia))))).
Qed.
