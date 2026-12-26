From L3 Require lin3e227_start lin3e476_step lin3e540_blocks lin3e540_entry lin3e540_start lin3e549_bounds lin3e558_action.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e549_bounds lin3e540_blocks lin3e540_entry lin3e540_start.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e227_start.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e540_start lin3e540_blocks.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e476_step lin3e558_action.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint rowActions P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, actionAt P (f u) a p z h i v /\
      rowActions P f (S u) l h i v b e w
 end.
Definition byCall ka j u a p z :=
 schedule ka 4 (callDate u-4) false (jump_at ka) (firstReturn ka j) a p z.
Definition openingFour ka j :=
 schedule ka 0 4 true (firstHeight ka) (zStart ka j)
   false (jump_at ka) (firstReturn ka j).
