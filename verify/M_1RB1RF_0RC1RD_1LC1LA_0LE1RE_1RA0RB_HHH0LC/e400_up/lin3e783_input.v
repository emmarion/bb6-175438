From L3 Require lin3e267_law lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_fin lin3e41_tow lin3e550_first lin3e568_lead lin3e573_order lin3e579_speed lin3e584_plan lin3e584_row lin3e585_age lin3e585_origin lin3e586_orbit lin3e591_orbit lin3e591_tests lin3e591_transfer lin3e597_cut lin3e616_small lin3e641_shift lin3e685_cost lin3e686_pay lin3e687_link lin3e781_domain lin3e781_fields lin3e781_width lin3e782_start lin3e783_coeff lin3e783_offset lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e584_row lin3e267_law lin3e579_speed lin3e585_age lin3e585_origin lin3e9_inv lin3e39_inst lin3e584_plan lin3e641_shift.
Import ListNotations.
From L3 Require Import lin3e573_order lin3e686_pay lin3e781_fields lin3e781_domain lin3e782_start lin3e781_width lin3e783_coeff lin3e783_offset lin3e41_fin lin3e591_transfer lin3e591_orbit lin3e591_tests lin3e616_small lin3e550_first lin3e597_cut lin3e568_lead lin3e40_w4 lin3e685_cost lin3e687_link lin3e586_orbit lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount lamT kapT lin3e634_seed.next_input lin3e20_zone.Pnx p4 lin3e642_pay.visits_left.
Definition firstCredit k z a :=
 let d:=profile k (S z) in let X:=prior k z in
 rowCredit k (idx z) d X a /\ (dlo d<=X)%Z /\
 (p4 (2*speed (idx z)-7) | capital d X)%Z.
Lemma early_credit k z a :
 7<=k -> z+a+7=k -> firstCredit k z a.
Proof.
 intros K E. set (d:=profile k (S z)). set (r:=prior k z).
 pose proof (proj1 (prior_fields k z K ltac:(lia))) as A.
 pose proof (before_scale k z K ltac:(lia)) as U.
 pose proof (lamT_ge (idx z)) as T.
 destruct (positive_row k (S z) K ltac:(lia)) as (D & _ & C).
 split.
 - destruct (all_prices k (S z) a K ltac:(lia)) as (_ & _ & _ & _ & B).
   destruct (ready_all k (S z) a K ltac:(lia) ltac:(lia)) as (_ & _ & _ & _ & _ & Link).
   replace (S z+3) with (idx z) in B by (unfold idx,rowIndex;lia).
   rewrite Link in B. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
   apply (covers_smaller _ _ _ _ _ B). fold d r in A,U. change (0<capital d r<=capital d (amount k (S z)))%Z. nia.
 - split;[exact (proj1 (prior_domain k z K ltac:(lia)))|].
   pose proof (proj1 (proj2 (ready_all k (S z) a K ltac:(lia) ltac:(lia)))) as V.
   unfold startDigits in V. rewrite <-U in V.
   set (h:=2*speed (idx z)-8).
   assert (B:8<=speed (idx z)).
   { unfold speed. pose proof (Nat.pow_nonzero 2 (idx z) ltac:(lia));lia. }
   assert (J:speed (idx z)+S h<=digits (rowIndex (S z))) by (unfold digits,h,idx in *;lia).
   pose proof (proj2 (pre_width _ _ _ _ V) J) as M.
   apply Z.mod_divide in M;[|pose proof (mZ_pos h);lia].
   replace (2*speed (idx z)-7) with (S h) by (unfold h;lia).
   rewrite p4_eq. exact M.
Qed.
Theorem early_offset k z a h :
 60<=k -> z+a+7=k -> roomAt k h ->
 offsetAt h (lamT (idx z)) (capital (profile k (S z)) (prior k z))
   (earlyCoef z*impulse k).
Proof.
 intros K E [J H].
 destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (strict_limit k x y ltac:(lia) X Y ltac:(pose proof (far_price k x K X);lia)) as A.
 pose proof (account_offset k x y h z K X A J H) as O.
 assert (U:totalR (accountAt k z)=capital (profile k z) (amount k z)).
 { destruct z as [|z].
   - exact (proj2 (proj2 (proj2 (start_link k x y ltac:(lia) X Y)))).
   - exact (proj2 (proj2 (proj2 (proj2 (proj2
       (ready_all k (S z) (S a) ltac:(lia) ltac:(lia) ltac:(lia))))))). }
 rewrite U in O. set (i:=S (rowIndex z)).
 replace (idx z) with (S i) by reflexivity. rewrite lamT_S.
 unfold earlyCoef. rewrite <-Z.mul_assoc.
 exact (prior_offset (PL k (S i)) _ _ _ _ _ (lamT_ge i)
    (Nat.lt_le_trans _ _ _ H (sizes_grow k (rowIndex z))) O
    (prior_weight k z ltac:(lia) ltac:(lia))).
Qed.
