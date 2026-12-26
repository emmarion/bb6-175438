(* lin3ya0_z_w48_c_w32_child: lin3w48_c_w32_child, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e83_law lin3f01_guard lin3f01_site lin3f03_guard lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w07_pair lin3xs6_z_w07_pair lin3w23_marker lin3w32_cstop lin3xs6_z_w32_cstop lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_dec lin3ya0_z_w48_c_w14_dec lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3x04_site lin3x04_step lin3xs6_z_x04_step.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
From L3 Require Import lin3e668_law lin3e786_switch.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e83_law lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
From L3 Require Import lin3f01_site lin3f01_guard lin3f03_guard lin3e659_bound lin3e504_hist lin3e696_law lin3e695_law lin3f18_sweep.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3f18_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_site.
From L3 Require Import lin3x04_step lin3xs6_z_x04_step lin3x04_site lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w32_child.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Open Scope nat_scope.
Theorem child_step_three3 n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=CrossThree -> tailArith k q CrossThree -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> seedGap k ->
 rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8).
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc EP S2 RC Cs Ta Lm Sg Rfi C12 C2 Cq3 St SE Dec Start Nx.
 assert (K7:7<=k) by lia. pose proof (pk_big k K7) as PKb.
 assert (C0:33<=3*PK k+8<=4*PK k+9) by lia. assert (C1:32<=3*PK k+8) by lia.
 assert (Hh:8*q+36<=2*(20+4*q)<=8*q+42) by lia.
 assert (Tg:lin3f01_site.tailGuard n q CrossThree).
 { pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
   exact (G (lin3f03_guard.arith_four k q CrossThree Ta)). }
 pose proof (site_law_guard n CrossThree K7 K4 Cs Tg) as Law.
 exact (child_step_gen4L n0 z CrossThree (20+4*q) (3*P+7) (3*PK k+8) src Ek K4 Z1 Zc C0 Hh EP S2 RC Law
   (lin3xs6_z_w32_cstop.child_stop_three n z Ek K4 Cs Ta Lm RC Sg) (child_root_threeH n (3*PK k+8) K7 C1 Rfi C12 C2 Cq3) St SE Dec Start Nx).
Qed.
Theorem child_level_step_three3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 chooseStop k q=CrossThree -> tailArith k q CrossThree -> seedGap k -> (64<=pK k)%Z ->
 rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=3 ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ya0_z_w48_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3w48_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (20+4*q) (3*P+7) (3*PK k+8).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta Sg Pk First C12 Cq3 M2 EX EF T Ct G Last Start Nx.
 assert (K7:7<=k) by lia.
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & St & S2 & _).
 exact (child_step_three3 n0 z src Ek K4 Z1 Zc (lin3ya0_z_w48_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 (or_introl First) Cs Ta (lin3w23_marker.last_marker k K7 Pk) Sg
   First C12 M2 Cq3 St (lin3ya0_z_w48_c_w14_dec.ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) (lin3ya0_z_w48_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
End WidthS.
