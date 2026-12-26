From L3 Require lin3e20_zone lin3e512_turn lin3e525_plan lin3e525_root lin3e527_four.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_plan lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e20_zone lin3e512_turn lin3e527_four lin3e525_root lin3e525_plan.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma top_four ka d G z :
 call ka (2*d+3) (lastRow ka d G) [] z ->
 calls ka (2*d) 4 (startRow d G) [] (startRow (S (S d)) (refund ka d)) z.
Proof.
 intro C. destruct (three_calls ka d G []) as (a & V & b & X & y & Y & E & ->).
 exists a. split;[exact V|]. exists b. split;[exact X|]. exists (@nil lev). split;[exact Y|].
 cbn [calls]. rewrite E. replace (S (S (S (2*d)))) with (2*d+3) by lia.
 exists z. split;[exact C|]. rewrite restart_fields. auto.
Qed.
Local Open Scope nat_scope.
