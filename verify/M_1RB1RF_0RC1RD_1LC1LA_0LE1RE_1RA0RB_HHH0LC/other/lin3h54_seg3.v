From L3 Require lin3h44_base lin3h51_blank.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h51_blank.
Local Open Scope nat_scope.
Ltac wz := (pose proof lin3h44_base.win_level; pose proof lin3h44_base.winN_val; pose proof lin3h44_base.win_level_val; lia).
