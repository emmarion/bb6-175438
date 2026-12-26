(* lin3ya0_z_w48_c_w24_step: lin3w48_c_w24_step, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e504_hist lin3e573_order lin3e668_law lin3e671_law lin3e699_guard lin3e83_law lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v04_band lin3v05_end lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w24_rootg lin3w24_tight lin3xs6_z_w24_tight lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w17_step lin3ya0_z_w48_c_w17_step lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e671_law.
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
From L3 Require Import lin3e227_upper lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e699_guard.
From L3 Require Import lin3e504_hist.
From L3 Require Import lin3e668_law.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w24_step.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt lin3e659_bound.wideMarker.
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
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker valueAt lin3e570_row.rowPrice tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Theorem child_level_step_merge3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3v04_band.fullBand k q ->
 (tollL P<=valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) C (C/2))%Z -> 12<=C -> C+3<=q -> C mod 4=3 ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ya0_z_w48_c_w24_two.paidT k X F U2=true -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true ->
 lin3w48_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8).
Proof.
 intros n k q P C Ek K4 Z1 Zc B Toll C12 Cq3 M3 EX EF Tp T Ct Last Start Nx.
 assert (K7:7<=k) by lia.
 assert (Od:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (lin3w24_rootg.paid_odd k K7 Od Toll) as (First & Nt).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U2 K7 EX EF Tp) as (E2 & St & S2 & Ends).
 exact (lin3xs6_z_w24_tight.child_step_merge3_tight n0 z src Ek K4 Z1 Zc (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K7 Ek EX E2 T) S2 (or_introl First) B Nt
   First C12 M3 Cq3 St Ends (lin3ya0_z_w48_c_w17_step.child_dec_rest n z X U2 U3 U4 us Ek K7 EX E2 T Ct _ Last) Start Nx).
Qed.
End WidthS.
