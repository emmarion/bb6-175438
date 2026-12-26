From L3 Require lin3e223_place lin3e525_tick lin3h15_e505_pay lin3h16_e507_seq lin3h16_e512_turn.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h16_e512_turn.
Import ListNotations.
From L3 Require Import lin3h15_e505_pay lin3h16_e507_seq lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Definition callAmount ka d (G:N) : Z :=
 further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) (@lin3h16_e507_seq.fee true ka d)
   (@lin3h16_e512_turn.far true ka d G).
