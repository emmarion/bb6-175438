From L3 Require lin3e27_geo lin3e302_positive lin3e302_pure lin3e38_lvl lin3e39_inst lin3e39_link lin3e40_w4 lin3e41_tow lin3e42_fast lin3e508_dist lin3e516_order lin3e523_paid lin3e524_update lin3e530_ledger lin3e537_cross lin3e549_field lin3e549_weight lin3e566_weight lin3e573_order lin3e579_age lin3e579_speed lin3e584_plan lin3e584_row lin3e585_age lin3e585_odd lin3e585_origin lin3e586_gain lin3e634_seed lin3e635_phase lin3e641_seed lin3e685_cost lin3e686_pay lin3e687_link lin3e688_leaf lin3e689_next lin3e780_size lin3e781_cost lin3e781_input lin3e781_price lin3e781_width.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e523_paid lin3e524_update lin3e38_lvl lin3e549_field lin3e635_phase lin3e566_weight lin3e585_odd lin3e641_seed lin3e685_cost lin3e781_cost lin3e27_geo lin3e39_link lin3e39_inst lin3e40_w4 lin3e41_tow lin3e42_fast lin3e302_pure lin3e302_positive lin3e508_dist lin3e516_order lin3e530_ledger lin3e537_cross lin3e549_weight lin3e573_order lin3e579_age lin3e579_speed lin3e584_plan lin3e584_row lin3e585_origin lin3e585_age lin3e586_gain lin3e634_seed lin3e686_pay lin3e687_link lin3e688_leaf lin3e689_next lin3e780_size lin3e781_input lin3e781_width lin3e781_price.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lamT kapT next_input lin3e20_zone.Pnx lin3e93_sweep.p4 speed digits.
Definition prior k z := next_input (profile k z) (amount k z) 1.
Definition idx z := S (rowIndex (S z)).
Definition fitsPrior k z :=
 speed (idx z)+S (dh (profile k (S z))) <= digits (rowIndex (S z)).
Lemma before_scale k z :
 let d:=profile k (S z) in let X:=prior k z in
 7<=k -> z+6<=k ->
 (lamT (idx z)*capital d X=capital d (amount k (S z)))%Z.
Proof.
 intros d X K L. change (lamT (idx z)) with (dlam d).
 replace (amount k (S z)) with (scG (dlam d) (dkap d) X)
    by exact (proj1 (predecessor k z K L)).
 unfold capital. rewrite vL_scG. reflexivity.
Qed.
Lemma positive_digit a n : (0<=a)%Z -> odd_at n (15*a) -> (0<a)%Z.
Proof.
 intros L [b E]. pose proof (quad_pos n).
 assert (A:a<>0%Z).
 { intro T. rewrite T,Z.mul_0_r in E. symmetry in E. apply Z.mul_eq_0 in E. lia. }
 lia.
Qed.
Lemma prior_weight k z :
 let d:=profile k z in let f:=profile k (S z) in
 let l:=dlam d in let V:=capital d (amount k z) in
 7<=k -> z+6<=k ->
 (lamNext l*capital f (prior k z)=factor (dP d) l*(muL l*(l^3*V)))%Z.
Proof.
 intros d f l V K L. destruct (first_blocks k z K L) as [B F].
 pose proof (first_weight d (amount k z)
   (regA_PL k (S (S (rowIndex z))) ltac:(lia)) B F) as H.
 destruct (profile_next k z) as (_ & W & T). fold f d l in W,T.
 unfold capital at 1. rewrite W,T.
 pose proof (proj1 (proj2 (proj1 (proj1 (proj1 F 5 ltac:(lia)))))) as G.
 change (2<=l)%Z in G. fold l in H.
 unfold prior. fold d. unfold upMass in H. fold l in H.
 rewrite H. unfold anchor,cycleCore,passAt,inputAt. fold l.
 change (5-1) with 4. change (5/2-1) with 1.
 rewrite lin3e524_update.exit_mass,lin3e523_paid.scaled_mass by (try exact G;cbn;lia).
 change (Z.of_nat 1) with 1%Z. change (Z.of_nat (4-1)) with 3%Z.
 rewrite Z.pow_1_r. reflexivity.
Qed.
Lemma capped_fields k z :
 let f:=profile k (S z) in let X:=prior k z in
 7<=k -> z+6=k ->
 (0<capital f X)%Z /\ (X<=dM f)%Z /\ (alignedScan f X 0 <-> fitsPrior k z).
Proof.
 intros f X K L.
 pose proof (ready_all k z 0 K ltac:(lia) ltac:(lia)) as (_ & Dig & _ & _ & _ & Link).
 destruct (all_prices k z 0 K ltac:(lia)) as (_ & _ & _ & _ & Cover).
 set (d:=profile k z). set (i:=S (rowIndex z)).
 set (V:=capital d (amount k z)).
 replace (z+3) with i in Cover by (unfold i,rowIndex;lia).
 rewrite Link in Cover. change (covers k i V 9) in Cover.
 pose proof (prior_weight k z K ltac:(lia)) as E.
 change (lamNext (lamT i)*capital f X=childWeight (PL k (S i)) (lamT i) V)%Z in E.
 pose proof (prepaid_high k i V _ K Cover E) as High.
 pose proof (transfer_digit (PL k (S i)) i V _ Dig) as Mark.
 rewrite <-E in Mark.
 change (odd_at (speed (S (rowIndex z))*3+digits (rowIndex z))
         (15*(lamT (idx z)*capital f X))) in Mark.
 rewrite <-next_digits in Mark.
 assert (Pos:(0<capital f X)%Z).
 { assert (T:(0<childWeight (PL k (S i)) (lamT i) V)%Z).
   { unfold childWeight. apply Z.mul_pos_pos;[apply factor_pos,lamT_ge|].
     pose proof (lamT_ge i). apply Z.mul_pos_pos;[unfold muL;lia|].
     apply Z.mul_pos_pos;[apply Z.pow_pos_nonneg;lia|exact (proj1 Cover)]. }
   pose proof (lamNext_ge _ (lamT_ge i)). nia. }
 split;[exact Pos|].
 destruct (positive_row k (S z) K ltac:(lia)) as [D [_ C]]. split.
 - apply (proj2 (price_strict _ (dkap f) _ _ (proj1 (proj2 D)))). exact High.
 - rewrite youngest by assumption. unfold enoughAge.
   change (Z.of_nat (0-0/2)) with 0%Z. rewrite Z.pow_0_r,Z.mul_1_l.
   exact (pre_width _ _ _ _ Mark).
Qed.
Theorem prior_fields k z :
 let d:=profile k (S z) in let X:=prior k z in
 7<=k -> z+6<=k ->
 (0<capital d X)%Z /\ (X<=dM d)%Z /\ (alignedScan d X 0 <-> fitsPrior k z).
Proof.
 intros d X K L. destruct (Nat.eq_dec (z+6) k) as [Cap|Cap];[exact (capped_fields k z K Cap)|].
 destruct (ready_all k (S z) (k-7-z) K ltac:(lia) ltac:(lia)) as [[U _] [V _]].
 pose proof (positive_digit _ _ U V) as Y.
 pose proof (before_scale k z K ltac:(lia)) as E.
 pose proof (lamT_ge (idx z)) as G.
 unfold startDigits in V. fold d X in U,V,E,Y.
 assert (A:(0<capital d X)%Z) by nia.
 split;[exact A|]. split.
 - pose proof (child_admts k z K ltac:(lia)) as H. rewrite clock_child in H.
   change (loneAdmission d (amount k (S z))) in H.
   refine (Z.le_trans _ _ _ _ (proj2 (proj1 (lone_range _ _ H)))).
   apply (proj2 (price_order (dlam d) (dkap d) _ _ G)).
   change (capital d X<=capital d (amount k (S z)))%Z. nia.
 - destruct (positive_row k (S z) K ltac:(lia)) as [T [_ C]].
   rewrite youngest by assumption. unfold enoughAge.
   change (Z.of_nat (0-0/2)) with 0%Z. rewrite Z.pow_0_r,Z.mul_1_l.
   rewrite <-E in V. exact (pre_width _ _ _ _ V).
Qed.
