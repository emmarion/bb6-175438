(* lin3xs6_z_xq3_root: lin3xq3_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xq3_root. *)
From BusyCoq Require Individual62.
From L3 Require lin3xi2_seed lin3i24_root lin3xs6_z_i24_root lin3i24_link lin3xs6_z_i24_link lin3e716_fields.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e35_kap lin3e38_lvl lin3e39_sz lin3e42_fast lin3e525_tick lin3e548_cut lin3e557_fields lin3e668_law lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e716_fields lin3e720_land lin3e720_law lin3e722_place lin3e722_price lin3e724_origin lin3e724_save lin3e786_fields lin3e786_switch lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f79_base lin3h97_link lin3xs6_z_h97_link lin3i24_link lin3xs6_z_i24_link.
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
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e786_fields lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e786_switch lin3e668_law lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e557_fields lin3e720_land lin3e720_law lin3e722_place lin3e722_price lin3e724_save lin3e724_origin lin3e39_sz lin3e42_fast.
From L3 Require Import lin3xq3_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom secondOut.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom secondOut.
Local Open Scope nat_scope.
Section Third.
Local Opaque placed merged slots.
Theorem third_bottomB r X k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=3 ->
 Z.to_nat (r-536870911)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin r X KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+3*P+7) 3 e /\
  den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 destruct (lin3i24_root.third_facts k C K F L12 H) as (L & Pair). fold u P in Pair.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 pose proof (lin3xs6_z_f23_read.lift_any r X P KE 0 q 3 s R0 X0 ltac:(unfold Pnx in Q;lia) A) as A1.
 destruct (lin3xs6_z_i24_link.pair_plain (r+1) P _ _ q s R1 L Pair ltac:(lia) Lim A1) as (obj & len & e & Run & End & Dn).
 exists obj,len,e. split;[exact Run|].
 split;[replace (r+2)%Z with (r+1+1)%Z by lia;exact End|].
 unfold lin3xi2_seed.bottomB. cbv zeta. fold C. rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 H). fold u.
 unfold lin3e716_fields.originalRear. fold P. exact (Dn _).
Qed.
End Third.
