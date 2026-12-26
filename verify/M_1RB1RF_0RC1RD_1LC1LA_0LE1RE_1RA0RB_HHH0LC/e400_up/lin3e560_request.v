From L3 Require lin3e371_end lin3e521_scale lin3e540_visit lin3e558_action.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e540_visit.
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
From L3 Require Import lin3e540_visit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e558_action lin3e521_scale.
Local Open Scope nat_scope.
Lemma order_action P r a p z b e w :
 actionAt P r a p z b e w -> p<=e.
Proof.
 intro V. destruct V.
 - lia.
 - exact (Nat.lt_le_incl _ _ (short_grows j p)).
 - unfold dbHeight,lin3e371_end.endHeight. lia.
Qed.
