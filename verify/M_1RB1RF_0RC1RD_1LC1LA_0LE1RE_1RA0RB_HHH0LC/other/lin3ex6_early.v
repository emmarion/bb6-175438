From L3 Require lin3e213_train lin3e221_loop lin3e223_place lin3e93_sweep lin3h05_origin lin3h07_free lin3h09_side lin3h12_route lin3h13_start lin3h14_open lin3h56_fact lin3h56_root lin3x03_pay.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e213_train.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e213_train lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h07_free lin3h09_side lin3h12_route lin3h14_open.
Import ListNotations.
From L3 Require Import lin3h13_start lin3h56_fact.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque lin3h15_e505_pay.exitPay.
Local Opaque lin3h15_e504_hist.due.
From L3 Require Import lin3h56_root.
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem far_coveredD n Fb tail Q N a s g z mid c :
 let ka:=level n in
 (1<=Q)%nat -> roomAtO true n N ->
 (38*p4 c<=Z.of_nat g)%Z ->
 irrFar n Fb a s g tail Q z mid ->
 coveredD c (upperP ka) (fun J=>lineT ka J) N Q a s g z.
Proof.
 intros ka Yg Room Res Far q a1 j g1 t L A. apply fact_cases. intro Jc.
 destruct (scheduleY n Fb tail q Q a s g z a1 j g1 t mid ltac:(fold ka;pose proof I;lia)
   ltac:(intro Hq;apply (earlier_roomO true n (Q+q-1) N);[lia|exact Room]) A
   ltac:(pose proof (lin3h12_route.four_le j c Jc);lia) Far) as (dst & _ & Far2 & Lo & Hi).
 apply (far_factD n Fb tail (Q+q) a1 j g1 t dst c ltac:(fold ka;pose proof I;lia)
   (earlier_roomO true n (Q+q) N ltac:(lia) Room));[|exact Far2].
 intros e He.
 pose proof (lin3h12_route.four_lt j (S j) ltac:(lia)) as M1.
 pose proof (lin3h12_route.four_le (S (S j)) e ltac:(lia)) as M2.
 pose proof (lin3h12_route.four_lt (S j) (S (S j)) ltac:(lia)) as M3.
 pose proof (lin3h12_route.four_le e c ltac:(lia)) as M4.
 pose proof (four_pos j). lia.
Qed.
