From L3 Require lin3e257_budget lin3e257_div lin3e257_forget lin3e257_gate lin3e257_link lin3e258_forecast lin3e261_birth lin3e261_last lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_gate lin3e257_budget lin3e257_link lin3e257_forget lin3e258_forecast.
Import ListNotations.
From L3 Require Import lin3e261_last lin3e261_birth lin3e257_div.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition payment d r (v:fields) :=
 let '(n,_,a,_):=v in
 match a with Some g=>token (dP d) (outR d r n) g | None=>0 end.
Definition birthOK d e r v :=
 (0<markers v)%nat /\ seedRoom e (forecast d r v) /\
 joins d e [outR d r (markers v-1)] (Z.to_N (payment d r v)-2)%N=true.
Definition retained d r rs v :=
 returnedD d r rs (payment d r v).
Local Opaque outR token bill lin3e9_unit.KR lin3e230_cost.thirdGap joins seedRow lin3e34_tr.B0of.
