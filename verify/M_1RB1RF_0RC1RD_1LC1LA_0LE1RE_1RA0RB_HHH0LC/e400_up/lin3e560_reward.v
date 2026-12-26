From L3 Require lin3e213_contact lin3e214_end lin3e306_gap lin3e371_end lin3e372_price lin3e38_lvk lin3e41_tow lin3e42_fast lin3e521_scale lin3e537_contact lin3e537_cross lin3e539_limit lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e257_gate.outR.
From L3 Require Import lin3e537_cross lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e521_scale lin3e539_limit lin3e306_gap lin3e214_end lin3e537_cross lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e371_end lin3e537_contact lin3e213_contact lin3e38_lvk lin3e372_price lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma contact_floor q p D B :
 (10<=p)%nat -> (p+5<=q<=2*p)%nat -> ( 2*D<3*p4 q ->
 p4 (S (endHeight q p))<=endToken q p D B)%Z.
Proof.
 intros L H U.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q p D ltac:(lia) ltac:(unfold value;lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold endToken,endValue,dvValue,endHeight. lia.
Qed.
Theorem contact_price f p x v :
 let C:=dP f in let e:=dbHeight C p in
 RegA C -> spacing C p -> loneAdmission f x -> short_gap C v ->
 p4 (S e)<=reward C p x v<=16*p4 e.
Proof.
 intros C e R W A H.
 destruct (exact_gap _ _ H) as [J T].
 destruct (lone_band _ _ _ R A T) as [D U].
 destruct (proj2 (lone_range f x A)) as [B M].
 unfold e,dbHeight,reward. destruct W as [L E].
 split.
 - exact (contact_floor _ _ _ _ L E U).
 - apply end_limit;[exact L|exact E|exact D|].
   exact (point_bound C x _ R B M D).
Qed.
