From L3 Require lin3h15_base lin3h16_e511_scale.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h15_base lin3h16_e511_scale.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Lemma origin_span ka d : ka<=26 -> 2<=d -> ka+7<=@lin3h16_e511_scale.spanT true d.
Proof. intros K H. unfold lin3h16_e511_scale.spanT. change (@lineOg true) with 1. lia. Qed.
