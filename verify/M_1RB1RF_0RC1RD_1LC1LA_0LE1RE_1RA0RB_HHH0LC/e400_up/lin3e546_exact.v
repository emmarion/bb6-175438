From L3 Require lin3e502_date lin3e503_class lin3e503_high lin3e504_class lin3e505_pay lin3e546_band.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e502_date.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
From L3 Require Import lin3e504_class lin3e505_pay.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e505_pay lin3e503_class.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e503_high lin3e546_band.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma paid_after ka Q j m : 6<=ka -> m<=Q -> j<=m ->
 fitsLast ka Q m -> first_date ka+j<=Q ->
 exact_high ka (exitPay ka Q j).
Proof.
 intros K M J X D. rewrite <-mark_out by assumption.
 apply class_full;[lia|exact (current_band ka Q m j K M X J)|].
 exact (proj2 (marker_class ka (S Q) j K ltac:(lia)) ltac:(lia)).
Qed.
