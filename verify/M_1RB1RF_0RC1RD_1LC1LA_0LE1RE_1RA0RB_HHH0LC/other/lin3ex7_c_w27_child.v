From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e35_kap lin3e668_law lin3e671_law lin3e695_law lin3e696_last lin3e699_guard lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w14_dec lin3ex7_c_w14_facts lin3ex7_pow lin3f01_guard lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3x04_heads.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e696_last lin3e695_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f01_guard lin3e695_law lin3e696_last.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e787_stop lin3f01_guard.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Open Scope nat_scope.
Theorem child_level_step_four_extra n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> lin3f01_guard.tailArith k q lin3e787_stop.CrossFour ->
 ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 12<=C -> C+4<=q -> C mod 4=1 ->
 pK k=X -> Z.of_nat (lin3e668_law.finalCall C)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta NF Fu C12 Cq4 M1 EX EF T Ct G Last Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & St & S2 & _).
 destruct (lin3ex7_c_w14_facts.second_facts k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & _ & _ & _ & Wp).
 exact (lin3x04_heads.child_step_four_extra n0 z src Ek K4 Z1 Zc (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 Cs Ta
   NF Fu C12 M1 Cq4 Wp St (lin3ex7_c_w14_dec.ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) (lin3ex7_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
End WidthS.
