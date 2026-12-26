From L3 Require lin3e223_place lin3e288_reserve lin3e505_clock lin3h15_base lin3h15_e505_step lin3h16_e512_turn.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e505_clock lin3h15_base lin3h15_e505_step lin3h16_e512_turn.
Import ListNotations.
From L3 Require Import lin3e288_reserve.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Definition rowReady ka D G :=
 rich (upperP ka) G /\ ordinary (2*D+3) (lastRow ka D G) /\ fundsAt ka (2*D+3) (lastRow ka D G).
End Line.
