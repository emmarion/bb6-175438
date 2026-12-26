From L3 Require lin3e223_place lin3e255_tick lin3e257_forget lin3e257_gate lin3e257_measured lin3e259_index lin3e504_hist lin3e505_pay lin3e525_tick lin3e549_bounds lin3e549_second lin3e551_gap.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_forget lin3e255_tick lin3e257_measured lin3e259_index lin3e504_hist lin3e505_pay lin3e223_place lin3e549_bounds lin3e549_second.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token exitPay outR.
From L3 Require Import lin3e551_gap.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e504_hist.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition expected ka u :=
 snd (atR (lowD ka 3) 3 (due ka (launch u),
     (markerAt 2 (launch u),Z.to_N (normalGap ka u),None,None))).
Definition rootGate ka u :=
 match expected ka u with
 | (m,G,Some g,Some gf) =>
    G=sixGap (upperP ka) /\ (4100<=g)%N /\
    exists i j k, enough (root ka i j k) (exitPay ka (callDate u) m) g gf
 | _=>False
 end.
