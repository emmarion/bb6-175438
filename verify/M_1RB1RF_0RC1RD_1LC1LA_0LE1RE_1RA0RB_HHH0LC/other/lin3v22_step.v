From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e35_kap lin3e671_law lin3e690_price lin3e696_law lin3e699_guard lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3f01_site lin3f02_site lin3i22_rear lin3i25_band lin3r_rules lin3v17_child lin3v17_lopen lin3v17_lsize lin3v19_floor lin3v19_hbot lin3v19_hchild lin3v19_hstep lin3v22_cap lin3z07_cap.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e786_switch.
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
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f01_site lin3f02_site lin3e696_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e785_join lin3e756_wide.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f02_site lin3v17_child lin3v19_hbot lin3v19_hchild lin3v19_hstep.
Local Open Scope nat_scope.
Definition handOK n z hh rc cb : Prop :=
 lin3i25_band.irrBand (S n) (lin3v19_floor.resOf n) /\
 lin3v17_lopen.handFacts (S n) (childSizeH n z hh rc cb) /\
 (forall kd hd y len,childSizeH n z hh rc cb kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v).
Theorem child_step_sized n0 z mode hh rc cb mg3 fr3 yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> 1<=z -> 33<=cb<=4*PK k+9 -> 8*q+38<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 chooseStop k q=mode -> lin3f01_site.tailGuard n q mode ->
 childStopH n mode hh cb -> childRootH n rc cb -> secondToll k=true -> childSecond n mg3 fr3 ->
 childRowsH n z hh cb mg3 fr3 yhi ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ childOutH n z hh rc cb (lin3v19_floor.resOf n) dst /\ handOK n z hh rc cb.
Proof.
 intros n k q Ek K4 Z1 C0 Hh EP S2 RC Cs Guard Pass Root St Sec Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 pose proof (proj2 (proj1 (proj2 Root))) as Rc.
 destruct (lin3v19_floor.child_floor_step n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3v22_cap.rows_yhi n z hh cb mg3 fr3 yhi Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (child_stepH n0 z mode hh rc cb mg3 fr3 (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 C0 EP S2 RC Cs
   Guard Pass Root St Sec Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3v22_cap.hand_facts n z hh rc cb Ek Ev E Hh (proj2 C0) Rc).
 - intros kd hd y len H. exact (lin3v22_cap.hand_win n z hh rc cb kd hd y len Ek Ev E Hh (proj2 C0) Rc H).
Qed.
