From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e699_guard lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e83_law lin3e9_unit lin3ex7_c_w12_level lin3ex7_c_w14_dec lin3ex7_c_w14_facts lin3ex7_pow lin3f01_guard lin3f03_guard lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3w11_rows lin3w23_marker lin3w32_cthree lin3w56_head lin3x04_step lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_slot.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e35_kap lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e786_switch lin3e223_place lin3e83_law lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f01_guard lin3f03_guard lin3e659_bound lin3e504_hist.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3e728_guard lin3e729_caller lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e785_join lin3e756_wide lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e787_stop lin3f01_guard lin3f03_guard.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e659_bound lin3e729_caller lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Open Scope nat_scope.
Theorem occ_stop_three n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3f01_guard.tailArith k q lin3e787_stop.CrossThree ->
 0<lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3e671_law.rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.childStopO n lin3e787_stop.CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q Ek K4 Stop Ar Lm Odd XA Gap. assert (K7:7<=k) by lia.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek (le_n _)) as U4.
 exact (lin3x05_child.stop_of_exitO n lin3e787_stop.CrossThree (20+4*q) (3*PK k+8) K7 ltac:(fold k;lia) Lm Odd XA Gap (lin3w32_cthree.three_exit n K7 K4 Stop Ar U4) U4).
Qed.
Theorem occ_law_three n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3f01_guard.tailArith k q lin3e787_stop.CrossThree ->
 lin3x05_child.siteLawO n lin3e787_stop.CrossThree.
Proof.
 intros k q K7 K4 Cs Ta. apply (lin3x05_law.occ_law_guard n lin3e787_stop.CrossThree K7 K4 Cs).
 pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
 exact (G (lin3f03_guard.arith_four k q lin3e787_stop.CrossThree Ta)).
Qed.
Theorem occ_step_three3 n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let v:=lin3e729_caller.returnFields (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (lin3e653_start.horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> lin3e786_test.secondOK k=true ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3f01_guard.tailArith k q lin3e787_stop.CrossThree ->
 C mod 4=3 -> 12<=C -> lin3x05_case.lowBand k -> lin3x05_child.occGap k ->
 0<lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> C+4<=q -> lin3e786_switch.secondToll k=true ->
 lin3w56_head.secondEndsX n -> lin3v23_rows.childDec4 n z (lin3f27_link.botFront lin3f27_link.FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (6*P+18) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (6*P+18) (3*PK k+8).
Proof.
 intros n k q P C v Ek K4 Z1 Zc EP S2 Cs Ta Mo L12 LB Gap Lm Cq4 St SE Dec Start Nx.
 assert (K7:7<=k) by lia. pose proof (lin3x04_step.pk_big k K7) as PKb.
 destruct (lin3x05_case.case_three_low k K7 Mo LB St) as (RC & X4). pose proof (proj1 LB) as Odd. pose proof (lin3x05_guard.case_cap k K7 RC) as XA.
 assert (C0:33<=3*PK k+8<=4*PK k+9) by lia.
 assert (Hh:8*q+36<=2*(20+4*q)<=8*q+42) by lia.
 exact (lin3w56_head.child_step_genO3 n0 z lin3e787_stop.CrossThree (20+4*q) (3*PK k+8) src Ek K4 Z1 Zc C0 Hh EP S2 RC (occ_law_three n K7 K4 Cs Ta)
   (occ_stop_three n z Ek K4 Cs Ta Lm Odd XA Gap) Mo L12 X4 Cq4 St SE Dec Start Nx).
Qed.
Theorem child_level_step_three_occ3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3f01_guard.tailArith k q lin3e787_stop.CrossThree ->
 lin3x05_case.lowBand k -> lin3x05_child.occGap k -> (64<=pK k)%Z -> 12<=C -> C+4<=q -> C mod 4=3 ->
 pK k=X -> Z.of_nat (lin3e668_law.finalCall C)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3ex7_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (6*P+18) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (6*P+18) (3*PK k+8).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta LB Gap P64 C12 Cq4 M3 EX EF T T2 Ct G Last Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (V2 & St & S2 & _).
 pose proof (lin3w23_marker.last_marker k K7 P64) as Lq. fold q in Lq.
 destruct (lin3ex7_c_w14_dec.ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) as (E5 & E2 & EA & _).
 fold k C in E5,E2,EA.
 assert (SE:lin3w56_head.secondEndsX n).
 { unfold lin3w56_head.secondEndsX. cbv zeta. fold k C. rewrite (lin3x05_slot.final_next C C12 M3).
   split;[clear -E5;lia|]. unfold lin3e728_guard.endsFit. cbv zeta. split;[exact E2|]. split;[exact EA|].
   destruct (lin3ex7_c_w12_level.cut_facts k 0 (horizonX k) (S (S (lin3e668_law.finalCall C))) U2 (F+2)%Z X K7 EX V2 ltac:(clear -EF;lia) T2)
     as (h & Eh & _ & _ & _ & _ & Zr & _ & _).
   replace (S (S (lin3e668_law.finalCall C))-1) with (S (lin3e668_law.finalCall C)) in Zr by lia.
   rewrite (lin3x05_slot.final_next C C12 M3). exact (lin3w11_rows.row_zero k 0 _ _ _ K7 (lin3w11_rows.row_second k K7) Zr). }
 exact (occ_step_three3 n0 z src Ek K4 Z1 Zc (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 Cs Ta
   M3 C12 LB Gap Lq Cq4 St SE (lin3ex7_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
End WidthS.
