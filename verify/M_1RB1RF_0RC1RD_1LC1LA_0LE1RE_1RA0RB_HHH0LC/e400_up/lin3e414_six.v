From L3 Require lin3e263_age lin3e389_date lin3e414_grow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e389_date lin3e263_age lin3e414_grow.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma delays175 : delays_ok 2 highMode 175.
Proof. change (0<=43 /\ 3<=10 /\ 0=0 /\ created=created). repeat split;lia. Qed.
Local Opaque lin3e283_test.canPay lin3e273_local.payable lin3e261_pay.birthOK lin3e258_forecast.forecast lin3e390_depth.outputB lin3e283_scheme.rows_at lin3e283_scheme.scheduled lin3e41_tow.TInv lin3e227_relay.balanceAt.
