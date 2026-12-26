From L3 Require lin3e514_place lin3e525_depth lin3e540_blocks lin3e540_visit lin3e559_bill.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e540_visit lin3e540_blocks.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e540_blocks lin3e540_visit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e525_depth lin3e514_place lin3e559_bill.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma regular_schedule k Q q z w :
 bills k Q q z w -> forall b e,schedule k Q q b e z b e w.
Proof.
 revert Q z. induction q as [|q IH];intros Q z F b e.
 - subst. cbn [bills] in F. exact (conj eq_refl (conj eq_refl F)).
 - destruct F as (v & V & T). exists b,e,v.
   exact (conj (regularVisit k Q b e z v V) (IH _ _ T b e)).
Qed.
Definition firstAbove k j := [placed k 2 (firstToken k j)].
