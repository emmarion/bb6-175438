From L3 Require lin3e270_range lin3e41_tow lin3e42_fast lin3e570_row lin3e573_land lin3e579_class lin3e579_tower lin3e581_range lin3e582_route lin3e584_plan lin3e584_row lin3e585_hit lin3e588_cost lin3e616_small lin3e630_seed lin3e642_fund lin3e642_pay lin3e645_wide lin3e685_cost lin3e686_room.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e270_range lin3e570_row lin3e573_land lin3e579_class lin3e581_range lin3e582_route lin3e584_row lin3e584_plan lin3e585_hit lin3e588_cost lin3e616_small lin3e642_pay lin3e642_fund lin3e645_wide lin3e685_cost.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
From L3 Require Import lin3e630_seed lin3e42_fast lin3e579_tower lin3e686_room.
Local Open Scope nat_scope.
Lemma positive_row k z : 7<=k -> 1<=z<=k ->
 LvD (profile k z) /\ RegA (dP (profile k z)) /\ compatible (profile k z).
Proof.
 intros K Z0. destruct (Nat.eq_dec z 1) as [->|D];[|apply all_profiles;lia].
 split;[exact (young_ok k K)|]. split;[exact (regA_PL k 5 ltac:(lia))|].
 unfold profile. apply generated_class;[lia|].
 pose proof (proj1 (young_width k K)) as U. unfold childH in U. lia.
Qed.
Lemma paid_small k z a :
 let d:=profile k z in let r:=amount k z in
 7<=k<60 -> 1<=z -> z+a+6=k -> ready k z ->
 forall u,u+4<=visits_left a -> fourFund d r u.
Proof.
 intros d r [K H] L E (C & A & B).
 destruct (positive_row k z K ltac:(lia)) as (D & R & Q).
 destruct (small_speed k z ltac:(lia) H) as [T J].
 pose proof (use_full k z _ D R eq_refl Q C T B
   (price_safe k z a (visits_left a) K E (le_n _))) as F.
 intros u U. split;[intros h G;apply F;lia|].
 assert (W:forall h,S u<=h<=u+3 -> rowFund d r h) by (intros h G;apply F;lia).
 pose proof (row_hit d r u R (proj1 C) W) as P.
 apply (accepted_route _ _ _ P).
 set (i:=rowIndex z) in *. exists (childH k i),(childH k i),0.
 destruct (all_width k z K ltac:(lia)) as [X Y].
 exact (precise_hit k i (rowClass z) (span k i) 0 0 0 r u ltac:(lia) ltac:(unfold i,rowIndex;lia)
   X Y D (W (S u) ltac:(lia)) (W (S (S u)) ltac:(lia)) (proj1 P) A (Nat.le_trans _ _ _ J (Nat.le_add_l _ _))).
Qed.
