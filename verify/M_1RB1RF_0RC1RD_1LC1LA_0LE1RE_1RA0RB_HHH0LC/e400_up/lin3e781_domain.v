From L3 Require lin3e15_ucls lin3e302_positive lin3e34_tr lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e503_direct lin3e537_cross lin3e570_row lin3e573_order lin3e584_row lin3e586_gain lin3e586_orbit lin3e587_edge lin3e587_inside lin3e686_pay lin3e780_marker lin3e781_fields lin3e781_floor.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e15_ucls lin3e34_tr lin3e503_direct lin3e38_lvl lin3e781_fields lin3e40_w4 lin3e41_tow lin3e302_positive lin3e537_cross lin3e570_row lin3e573_order lin3e584_row lin3e586_gain lin3e586_orbit lin3e587_edge lin3e587_inside lin3e686_pay lin3e780_marker lin3e781_floor.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount lin3e39_inst.lamT lin3e39_inst.kapT lin3e634_seed.next_input lin3e20_zone.Pnx lin3e93_sweep.p4 lin3e579_speed.speed lin3e585_origin.digits.
Theorem prior_domain k z :
 let d:=profile k (S z) in let X:=prior k z in
 7<=k -> z+6<=k -> lin3e587_edge.inRange d X 0.
Proof.
 intros d X K L.
 destruct (prior_fields k z K L) as (A & M & _).
 pose proof (proj1 (positive_row k (S z) K ltac:(lia))) as D. fold d in D.
 split.
 - set (i:=S (rowIndex z)).
   apply (proj2 (price_order _ (dkap d) _ _ (proj1 (proj2 D)))).
   change (capital d (dlo d)<=capital d X)%Z. unfold d at 2. rewrite profile_low.
   pose proof (prepaid_floor k i K) as B.
   pose proof (prior_weight k z K ltac:(lia)) as H.
   apply (proj2 (Z.mul_le_mono_pos_l _ _ 4 ltac:(lia))).
   exact (Z.le_trans _ _ _ B (from_weight _ _ _ _ (lamT_ge i) (factor_pos (PL k (S i)) _ (lamT_ge i)) A H)).
 - rewrite <-(proj1 (price_position d X 0 (proj1 (proj2 D)))). exact M.
Qed.
Theorem prior_admtted k z :
 7<=k -> z+6<=k -> fitsPrior k z -> firstAdmission k z.
Proof.
 intros K L W.
 destruct (prior_fields k z K L) as [A [_ E]].
 destruct (positive_row k (S z) K ltac:(lia)) as [D [R C]].
 pose proof (prior_domain k z K L) as M.
 pose proof (Z.lt_le_incl _ _ A) as U.
 exact (fund_inside _ _ _ _ D R U M (le_n 0)
   (aligned_inside _ _ _ _ D eq_refl R U M (le_n 0) (proj2 E W))).
Qed.
Definition priorTest k z :=
 let d:=profile k (S z) in let X:=prior k z in
 LandG (dcl d) (dP d) (Z.to_N X) /\ merge_test (dP d) (dD0 d) X.
Theorem admission_iff k z : 7<=k -> z+6<=k ->
 (firstAdmission k z <-> priorTest k z).
Proof.
 intros K L. set (d:=profile k (S z)). set (X:=prior k z).
 change (loneAdmission d X <-> LandG (dcl d) (dP d) (Z.to_N X) /\ merge_test (dP d) (dD0 d) X).
 split.
 - intros [[_ [_ [_ H]]] M]. change (newL (dP d) X nil) with (X::nil)%list in H.
   inversion H as [|? ? [_ A] _]. exact (conj A M).
 - intros [A M]. split;[|exact M]. destruct (positive_row k (S z) K ltac:(lia)) as [D [R _]].
   split;[exact D|]. split;[fold d in R;pose proof (proj1 (proj1 R));lia|].
   split;[constructor|]. change (newL (dP d) X nil) with (X::nil)%list.
   constructor;[|constructor]. split;[|exact A].
   exact (conj (proj1 (prior_domain k z K L)) (proj1 (proj2 (prior_fields k z K L)))).
Qed.
