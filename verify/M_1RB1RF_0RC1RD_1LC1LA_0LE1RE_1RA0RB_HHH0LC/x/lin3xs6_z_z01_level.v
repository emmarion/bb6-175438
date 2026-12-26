(* lin3xs6_z_z01_level: lin3z01_level WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3z01_level. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e35_kap lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e787_stop lin3e83_law lin3f01_guard lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v19_hstep lin3xs6_z_v19_hstep lin3v22_step lin3v23_rows lin3xs6_z_v23_rows lin3w12_level lin3xs6_z_w12_level lin3w14_dec lin3xs6_z_w14_dec lin3w14_facts lin3xs6_z_w14_facts lin3x16_rest lin3xs6_z_x16_rest lin3x32_frame lin3xs6_z_x32_frame.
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
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3v19_hstep lin3xs6_z_v19_hstep.
From Coq Require Import Lia.
From L3 Require Import lin3z01_level.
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
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation levelT := lin3xs6_z_w12_level.levelT.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Open Scope bool_scope.
Theorem child_level_step_two3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=lin3e223_place.upperP k in let C:=rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3f01_guard.tailArith k q lin3e787_stop.CrossTwo -> lin3f18_sweep.seedGap k ->
 lin3e695_law.rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=3 ->
 lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F ->
 levelT k z X F U2 U3 U4 us=true -> lin3w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v19_hstep.childOutH n z (19+4*q) (3*P+7) (2*PK k+4) (lin3v19_floor.resOf n) dst /\ lin3v22_step.handOK n z (19+4*q) (3*P+7) (2*PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta Sg First C12 Cq3 M2 EX EF T Ct G Last Start Nx.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & St & S2 & _).
 exact (lin3xs6_z_v23_rows.child_step_two3_tie n0 z src Ek K4 Z1 Zc (lin3xs6_z_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 (or_introl First) Cs Ta Sg
   First C12 M2 Cq3 St (lin3xs6_z_w14_dec.ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) (lin3xs6_z_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
