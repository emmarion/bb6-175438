From L3 Require lin3e787_stop lin3h92_meter lin3h94_tail.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Definition fourT n := S (S (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL (level n))))))).
Definition fourH n := S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n))))).
Definition fourI n := lin3e36_res.i0K (level n)+(lin3h94_tail.trailIndexO (level n) true (fourH n)-2).
Definition fourBand n : Prop :=
 lin3e787_stop.stopSpec (level n) (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL (level n))+8))
   (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL (level n)))))) lin3e787_stop.CrossFour /\
 ((2^pK (level n)<=1280*Yq (level n) (fourI n) (1+fourT n))%Z \/
  (4*2^pK (level n)<=3840*Yq (level n) (fourI n) (2+fourT n))%Z).
Definition qeFour n :=
 4*PK (level n)+12+lin3h94_tail.turnsLeftO true (S n) (fourH n)*(PK (level n)+3)+fourT n.
