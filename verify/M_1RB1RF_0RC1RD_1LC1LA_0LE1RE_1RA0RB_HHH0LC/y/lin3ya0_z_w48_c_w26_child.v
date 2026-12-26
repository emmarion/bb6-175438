(* lin3ya0_z_w48_c_w26_child: lin3w48_c_w26_child, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e35_kap lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e787_stop lin3e83_law lin3f01_guard lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w23_marker lin3w24_low lin3xs6_z_w24_low lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w17_step lin3ya0_z_w48_c_w17_step lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3x04_site lin3x04_stop lin3xs6_z_x04_stop.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
From L3 Require Import lin3e668_law.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_guard.
From L3 Require Import lin3f01_guard lin3e695_law lin3f18_sweep.
From L3 Require Import lin3e668_law.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e787_stop lin3f01_guard lin3f18_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3x04_site.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w26_child.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Theorem child_level_step_one0 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne -> lin3f01_guard.tailArith k q lin3e787_stop.CrossOne -> lin3f18_sweep.seedGap k -> (64<=pK k)%Z ->
 lin3e695_law.rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=0 ->
 pK k=X -> Z.of_nat (lin3e668_law.finalCall C)=F ->
 lin3ya0_z_w48_c_w24_two.paidT k X F U2=true -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (18+4*q) (3*P+9) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (18+4*q) (3*P+9) (PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Stop Ar Gap P64 First C12 Cq3 M0 EX EF Tp T Ct Last Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U2 K7 EX EF Tp) as (E2 & St & S2 & Ends).
 assert (Cb:33<=PK k+4<=4*PK k+9).
 { clear - P64. unfold PK. unfold pK in P64. lia. }
 pose proof (lin3f01_guard.last_guard n K7) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite Stop in Tg. specialize (Tg Ar).
 exact (lin3xs6_z_w24_low.child_step_genZT n0 z lin3e787_stop.CrossOne (18+4*q) (PK k+4) src Ek K4 Z1 Zc Cb ltac:(fold n k q;clear;lia)
   (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K7 Ek EX E2 T) S2 (or_introl First)
   (lin3x04_site.site_law_guard n lin3e787_stop.CrossOne K7 K4 Stop Tg)
   (lin3xs6_z_x04_stop.child_stop_one n z Ek K4 Stop Ar (lin3w23_marker.last_marker k K7 P64) (or_introl First) Gap)
   First C12 Cq3 (or_introl M0) St Ends (lin3ya0_z_w48_c_w17_step.child_dec_rest n z X U2 U3 U4 us Ek K7 EX E2 T Ct _ Last) Start Nx).
Qed.
End WidthS.
