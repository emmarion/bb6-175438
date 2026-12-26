From L3 Require lin3e299_loose lin3e41_tow lin3e42_fast lin3e520_gaps lin3e521_scale lin3e525_tick lin3e536_block lin3e536_flow lin3e537_cross lin3e539_limit lin3e540_cross lin3e558_action.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e540_cross.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e299_loose lin3e520_gaps lin3e537_cross.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e521_scale lin3e539_limit lin3e558_action lin3e536_flow lin3e536_block lin3e537_cross.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope nat_scope.
Definition paidContact C p x v := lin3e520_gaps.fresh (Z.to_nat (reward C p x v)).
Theorem narrow_contact d p x v :
 let C:=dP d in RegA C -> spacing C p -> loneAdmission d x -> narrowSeed C v ->
 (forall w,~Rise C x [loose C v] w) /\
 actionAt C x false p [loose C v] true (dbHeight C p) (paidContact C p x v).
Proof.
 intros C R S0 A N. split.
 - intros w. exact (no_upper_merge C v x w R N).
 - pose proof (proj1 (merge_debt C v x R N (proj1 (proj2 (lone_range d x A))))) as L.
   exact (turnContact C x [] [] C x v p (lin3e540_cross.touch d x v R A L) S0).
Qed.
