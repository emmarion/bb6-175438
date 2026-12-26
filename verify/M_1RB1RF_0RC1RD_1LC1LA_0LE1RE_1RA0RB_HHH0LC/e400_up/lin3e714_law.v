From BusyCoq Require TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e472_room lin3e608_fold lin3e702_case lin3e708_row lin3e709_seven lin3e709_stock lin3e710_rear lin3e712_rest lin3e712_view lin3e714_digit lin3e714_read lin3e714_unit lin3e93_sweep lin3e9_inv lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e472_room lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
From L3 Require Import lin3e223_place lin3e702_case lin3e35_kap lin3e608_fold lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e708_row lin3e709_stock lin3e9_inv lin3e710_rear lin3e20_zone lin3e709_seven lin3e712_rest lin3e712_view lin3e714_unit lin3e714_read lin3e714_digit lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP sweepSize level stock.
Definition pastUnit n q T dst :=
 let k:=level n in
 exists d W G t,outputPhase 9 (upperP k) (Nat.even (stock n q)) (sweepSize n q) 3 d /\
 Rep d W G /\ dst=counted (S n) d W G t (fun r=>trailR (previousGaps k q) (den T r)).
Theorem through_unit n q T c :
 let k:=level n in 7<=k -> lowerBand k q -> exactHead k q ->
 beforeHigh n q T c -> exists dst,c -[tm]->* dst /\ pastUnit n q T dst.
Proof.
 intros k K H X A.
 destruct (high_step n q T c K H X A) as (dst & U & B).
 unfold afterHigh in B. fold k in B. rewrite (end_digit k q K H) in B.
 exists dst. exact (conj U B).
Qed.
Local Transparent level.
Local Transparent upperP.
Theorem size_past :
 Z.of_nat (sweepSize 3 3484+upperP 7+4)=438384132%Z.
Proof.
 pose proof size_seven as V. pose proof seven_level as P.
 unfold upperP,Pnx,PK. lia.
Qed.
