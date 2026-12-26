(* lin3ya0_z_w56_child: lin3w56_child, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e35_kap lin3e653_start lin3e668_law lin3e671_law lin3e699_guard lin3e728_guard lin3e787_stop lin3e83_law lin3f01_guard lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w11_rows lin3w23_marker lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_dec lin3ya0_z_w48_c_w14_dec lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w56_head lin3xs6_z_w56_head lin3x05_case lin3x05_child lin3xs6_z_x05_child lin3x05_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e668_law.
From L3 Require Import lin3e653_start.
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
From L3 Require Import lin3f01_guard.
From L3 Require Import lin3e653_start lin3e668_law.
From L3 Require Import lin3e728_guard lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e787_stop lin3f01_guard.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w56_child.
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
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Theorem child_level_step_four_occ3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> lin3f01_guard.tailArith k q lin3e787_stop.CrossFour ->
 lin3x05_case.lowBand k -> lin3x05_child.occGap k -> (64<=pK k)%Z -> 12<=C -> C+4<=q -> C mod 4=3 ->
 pK k=X -> Z.of_nat (lin3e668_law.finalCall C)=F ->
 lin3ya0_z_w48_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ya0_z_w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3w48_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (6*P+18) (4*PK k+9) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (6*P+18) (4*PK k+9).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta LB Gap P64 C12 Cq4 M3 EX EF T T2 Ct G Last Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (V2 & St & S2 & _).
 pose proof (lin3w23_marker.last_marker k K7 P64) as Lq. fold q in Lq.
 destruct (lin3ya0_z_w48_c_w14_dec.ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) as (E5 & E2 & EA & _).
 fold k C in E5,E2,EA.
 assert (SE:lin3w56_head.secondEndsX n).
 { unfold lin3w56_head.secondEndsX. cbv zeta. fold k C. rewrite (lin3x05_slot.final_next C C12 M3).
   split;[clear -E5;lia|]. unfold lin3e728_guard.endsFit. cbv zeta. split;[exact E2|]. split;[exact EA|].
   destruct (lin3ya0_z_w48_c_w12_level.cut_facts k 0 (horizonX k) (S (S (lin3e668_law.finalCall C))) U2 (F+2)%Z X K7 EX V2 ltac:(clear -EF;lia) T2)
     as (h & Eh & _ & _ & _ & _ & Zr & _ & _).
   replace (S (S (lin3e668_law.finalCall C))-1) with (S (lin3e668_law.finalCall C)) in Zr by lia.
   rewrite (lin3x05_slot.final_next C C12 M3). exact (lin3w11_rows.row_zero k 0 _ _ _ K7 (lin3w11_rows.row_second k K7) Zr). }
 exact (lin3xs6_z_w56_head.occ_step_four3 n0 z src Ek K4 Z1 Zc (lin3ya0_z_w48_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 Cs Ta
   M3 C12 LB Gap Lq Cq4 St SE (lin3ya0_z_w48_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
End WidthS.
