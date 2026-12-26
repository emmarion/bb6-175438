From BusyCoq Require Individual62.
From L3 Require lin3w24_slot lin3i24_root lin3f27_link lin3i06_rear.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e35_kap lin3e38_lvl lin3e39_sz lin3e42_fast lin3e525_tick lin3e548_cut lin3e557_fields lin3e668_law lin3e671_law lin3e714_reserve lin3e714_train lin3e716_fields lin3e720_land lin3e720_law lin3e722_place lin3e722_price lin3e724_origin lin3e724_save lin3e786_fields lin3e786_switch lin3e93_sweep lin3f10_guard lin3f23_read lin3f79_base lin3h97_link lin3i24_link.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick.
Import ListNotations.
From L3 Require Import lin3e671_law lin3e786_fields lin3e786_switch lin3e223_place lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e714_reserve lin3e714_train lin3e786_fields lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom.
From L3 Require Import lin3e38_lvl lin3e786_switch lin3e668_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom secondOut.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom secondOut.
From L3 Require Import lin3e557_fields lin3e720_land lin3e720_law lin3e722_place lin3e722_price lin3e724_save lin3e724_origin lin3e39_sz lin3e42_fast.
Local Open Scope nat_scope.
(* lin3xs9 (ROOTGAP): the root slot of a date 3 mod 4 (paid unit, frozen word) read from V, i.e. right behind a unit with NOTHING saved (tight root); same count as lin3i24_root.third_bottom.  Not a statement that the machine never halts. *)
Local Transparent rootBottom.
Local Opaque placed merged slots secondOut.
Theorem third_bottom_V r k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rOK r -> rOK (r+2) -> 7<=k -> 12<=C -> C mod 4=3 ->
 Pnx P+36<=q -> q+3*P+12<=limit P ->
 margin r (p4 P) KV 0 (S q) 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+3*P+7) 3 e /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P R0 R2 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 destruct (lin3i24_root.third_facts k C K F L12 H) as (L & Pair). fold u P in Pair.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 destruct (lin3w24_slot.pair_from_V r P _ _ q s R0 L Pair Q Lim A) as (obj & len & e & Run & End & Dn).
 exists obj,len,e. split;[exact Run|].
 split;[exact (lin3i06_rear.margin_mono (r+1) (r+2) _ _ _ _ _ _ ltac:(unfold rOK in R0;lia) (lin3f27_link.p4_nonneg _) End)|].
 unfold rootBottom. cbv zeta. fold C. rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 H). fold u.
 unfold lin3e716_fields.originalRear. fold P. exact (Dn _).
Qed.
