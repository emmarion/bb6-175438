From L3 Require lin3e221_loop lin3h17_e512_turn lin3h18_cycle lin3x03_pay lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3h17_e512_turn lin3h18_cycle.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Notation ka9 := (level 5).
Local Notation rowReady9 D := (@rowReady true ka9 D (@lin3h17_e512_turn.refund true ka9 (D-2))).
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma origin_span ka d : ka<=ka -> 2<=d -> lin3x15_pay.anyDate ka d.
Proof. intros K H. exact I. Qed.
