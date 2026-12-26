(* lin3xs6_z_x48_gtight: lin3x48_gtight WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x48_gtight. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e35_kap lin3e437_six lin3e554_source lin3e653_start lin3e671_law lin3e690_price lin3e696_law lin3e699_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w24_tight lin3xs6_z_w24_tight lin3x48_gchain lin3xs6_z_x48_gchain lin3x48_gstep lin3xs6_z_x48_gstep lin3x48_gstop lin3xs6_z_x48_gstop.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e786_switch.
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
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e35_kap lin3e699_guard.
From L3 Require Import lin3e696_law.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e729_caller lin3f27_fold lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot lin3w24_tight lin3xs6_z_w24_tight lin3x48_gstop lin3xs6_z_x48_gstop lin3x48_gchain lin3xs6_z_x48_gchain lin3x48_gstep lin3xs6_z_x48_gstep.
From L3 Require Import lin3x48_gtight.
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
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Theorem child_step_gen4TG n0 z (TD:tdT) hh rc cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 siteLawG n TD -> childStopHG n TD hh cb -> childRootH n rc cb -> secondToll k=true ->
 secondEndsP n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb.
Proof.
 intros n k q v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Root St SE Dec Start Nx.
 assert (K7:7<=k) by lia.
 pose proof (child_second_tight n z true Ek SE) as Sec.
 pose proof (head_stdG n TD hh rc cb _ _ K7 C0 Pass Root St Sec) as Head.
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 pose proof (proj2 (proj1 (proj2 Root))) as Rc. cbv zeta in Rc.
 exact (child_step_sizedLG _ _ n0 z TD hh rc cb _ _ _ _ src Ek K4 Z1 (proj2 C0) ltac:(unfold k,n in *;lia) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
