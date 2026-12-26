From L3 Require lin3e213_train lin3e214_end lin3e216_room lin3e227_room lin3e288_class lin3e299_loose lin3e34_tr lin3e41_tow lin3e42_fast lin3e520_gaps lin3e521_scale lin3e525_tick lin3e536_block lin3e536_flow lin3e537_cross lin3e539_limit lin3e558_action lin3e558_quiet lin3e560_gap lin3e560_reward lin3e560_touch lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e525_tick lin3e213_train lin3e288_class.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e299_loose lin3e520_gaps lin3e537_cross lin3e93_sweep.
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
From L3 Require Import lin3e34_tr lin3e558_quiet lin3e521_scale lin3e539_limit lin3e227_room lin3e558_action lin3e536_flow lin3e536_block lin3e214_end lin3e537_cross lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e560_gap lin3e560_touch lin3e216_room lin3e560_reward lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma fresh_stock P M y e :
 RegA P -> (4*M<=4^Z.of_nat P)%Z -> 2*P+7<=e ->
 (p4 (S e)<=Z.of_nat y)%Z ->
 stocked P M (lin3e520_gaps.fresh y).
Proof.
 intros R A E Y.
 change (B0of P M<=Z.of_N (N.of_nat (y-2)))%Z.
 apply large_B0;[exact R|exact A|].
 pose proof (compare_p4 (P+P+7) (S e) ltac:(lia)) as D.
 rewrite !p4plus in D. change (p4 7) with 16384%Z in D.
 pose proof (four_pos P). nia.
Qed.
Theorem contact_stock d p x v :
 let C:=dP d in let e:=dbHeight C p in
 RegA C -> spacing C p -> loneAdmission d x -> narrowSeed C v ->
 (forall w,~Rise C x [loose C v] w) /\
 actionAt C x false p [loose C v] true e (paidContact C p x v) /\
 stocked C (dM d) (paidContact C p x v) /\
 strongPrice e (Z.to_nat (reward C p x v)).
Proof.
 intros C e R S0 A N.
 destruct (narrow_contact d p x v R S0 A N) as [F B].
 pose proof (proj1 (merge_debt C v x R N (proj1 (proj2 (lone_range d x A))))) as L.
 destruct (contact_price d p x v R S0 A L) as [Low Hi]. fold C e in Low,Hi.
 assert (Y:strongPrice e (Z.to_nat (reward C p x v))).
 { unfold strongPrice. pose proof (four_pos e). pose proof (four_pos (S e)).
   rewrite Z2Nat.id by lia. lia. }
 split;[exact F|]. split;[exact B|]. split;[|exact Y].
 exact (fresh_stock C (dM d) _ e R (max_width d (proj1 (proj1 A)))
   (proj1 (proj1 (db_scale _ _ S0))) (proj1 Y)).
Qed.
