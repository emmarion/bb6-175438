From L3 Require lin3e227_relay lin3e228_free lin3e255_tick lin3e257_budget.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_free lin3e227_relay.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e257_budget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lowD ka w := root ka (ka+5) (ka+6) w.
Local Opaque balanceAt localNext lin3e9_unit.KR lin3e20_zone.Pnx lin3e35_kap.PK tick.
Lemma slot_low ka w i t z :
 slot (lowD ka w) (balanceAt ka i t) z=advance ka i t z.
Proof. destruct z as [[[rs G] [g|]] b];reflexivity. Qed.
Local Opaque lin3e257_div.token lin3e229_facts.highLast lin3e257_gate.outR lin3e34_tr.B0of.
