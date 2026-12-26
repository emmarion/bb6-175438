From L3 Require lin3e626_kind lin3e93_sweep.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Open Scope nat_scope.
Definition kindCase (kd:lin3e93_sweep.kd) (sk:lin3e626_kind.suffixKind) (pk t e1:nat) :=
 (kd=KVk /\ sk=lin3e626_kind.PlainB /\ pk+2=e1 /\ pk<=t<=e1) \/
 (kd=KEk /\ sk=lin3e626_kind.DeathTrain /\ pk+2=e1 /\ t=e1) \/
 (kd=K1k /\ sk=lin3e626_kind.FrozenV /\ pk=e1 /\ t=e1+1).
