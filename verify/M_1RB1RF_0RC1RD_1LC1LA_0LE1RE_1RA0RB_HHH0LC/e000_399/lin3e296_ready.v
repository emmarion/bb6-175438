From BusyCoq Require Helper.
From L3 Require Import lin3e277_rows lin3e259_block lin3e264_layout lin3e137_cnt lin3e264_step lin3e273_local lin3e257_measured lin3e289_level lin3e289_lower lin3e284_period lin3e288_table lin3e287_level lin3e290_middle lin3e295_lift lin3e295_room.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e292_room.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3m2_ahalf lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e221_loop lin3e41_tow lin3e41_fin lin3e283_request lin3e268_profile lin3e263_age.
Local Open Scope nat_scope.
Definition ready_at m n irr l Rt v x u y a j w A b Q top c look i span :=
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let D:=table_at ka v x u y a j w in let mode:=established A 1 b in
 let r:=currentR ka A Q in let q:=S (Pnx (dP (D (S m)))) in
 let z:=output ka v x u y a j w A b m 0 Q top i in
 let tokenIn:=summit (S m) D mode Q r i in
 extraCount b Q=m /\ Q+i+1=16*b+cycle_length m /\
 synced (S m) (delayed A b m 0) Q i /\ uniform (S m) D /\
 2<=A /\ 16*b<=Q /\ 2<=look /\
 window ka (indexAt A Q) (waitingAt A Q) (i+look) /\
 2*pairsAt A (Q+i+1)<=N /\ headroom A Q (S i) look /\
 above_two m D mode Q r i /\ lin3e273_local.payable (D (S m)) tokenIn z /\
 lin3e277_rows.last_test (D (S m)) tokenIn z /\ separation q span /\
 compactInv n N l Rt d f p A b Q top c /\ WOv (S (S span)) *> 0inf=den Rt 0inf.
