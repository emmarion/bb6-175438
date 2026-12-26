(* lin3xs6_z_w36_chain: lin3w36_chain WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w36_chain. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e41_tow lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e714_train lin3xs6_z_e714_train lin3e768_choose lin3e776_step lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f34_entry lin3f49_tail lin3f74_low lin3v23_chain lin3xs6_z_v23_chain lin3v23_rowt lin3xs6_z_v23_rowt.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e223_place lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e671_law.
From L3 Require Import lin3e668_law.
From L3 Require Import lin3e653_start lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e223_place.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e653_start lin3e668_law.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3e776_step lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_entry lin3f31_ten lin3xs6_z_f31_ten lin3f49_tail lin3e584_row.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e768_choose lin3f34_entry lin3f27_fold lin3e653_start.
From L3 Require Import lin3f34_entry lin3f27_link lin3xs6_z_f27_link lin3f49_tail lin3f74_low lin3f31_ten lin3xs6_z_f31_ten.
From L3 Require Import lin3w36_chain.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3xs6_z_v23_chain.low10R lowa lowb).
Definition childRowsG n z hh cb mg3 fr3 fo yhi (ws:list rowD) : Prop :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (profile k (S z+(k-7-z))) in
 lin3e768_choose.extra k=false /\ rearIs k z ws /\
 lin3xs6_z_v23_rowt.rowsLink4 mg3 (Pnx P2) fr3 (low10R n hh cb) hi3 ws fo /\
 liftP (length ws) (Pnx P2)=D /\ rowsGrow ws<=rowsGrow (rearRows k z) /\
 forall w,tenFull k z (k-7-z) w ->
  tenShape w /\ exists bd,tenGuard1 (rowsMg mg3 ws) D fo w (low10R n hh cb) (hi3+rowsGrow ws) F1 bd yhi.
End Low.
