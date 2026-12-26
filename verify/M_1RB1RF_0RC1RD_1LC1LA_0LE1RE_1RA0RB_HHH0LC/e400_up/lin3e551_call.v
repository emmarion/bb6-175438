From L3 Require lin3e227_start lin3e257_measured lin3e258_forecast lin3e540_blocks lin3e540_entry lin3e544_align lin3e545_date lin3e549_bounds lin3e551_gap lin3e551_path.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e258_forecast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_measured lin3e549_bounds lin3e545_date lin3e544_align lin3e540_blocks lin3e540_entry.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e227_start lin3e551_path lin3e551_gap.
Local Open Scope nat_scope.
Lemma scheduled_gap ka u j b e w :
 6<=ka -> schedule ka 0 (launch u) true (firstHeight ka) (zStart ka j) b e w ->
 restoredHead ka u w.
Proof.
 intros K T. replace (launch u) with (4*S u+4) in T by (unfold launch;lia).
 destruct (split_schedule ka 0 (4*S u) 4 _ _ _ _ _ _ T) as (a & p & z & S0 & R).
 destruct (layout_at _ _ _ _ _ _ S0) as (d & D & _).
 exact (gap_restored ka u a p z b e w d K R
    (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed ka j) S0) D).
Qed.
Definition onCall ka u w := lin3e258_forecast.emit (lowD ka 3) (sight ka (callDate u) w).
Local Opaque lin3e504_hist.due lin3e257_forget.moveR.
