From L3 Require lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma origin_span ka d : ka<=166 -> 2<=d -> lin3x15_pay.anyDate ka d.
Proof. intros K H. exact I. Qed.
