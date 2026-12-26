(* lin3xs6_z_v19_hstep: lin3v19_hstep WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v19_hstep. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e112_cls lin3e20_zone lin3e221_loop lin3e35_kap lin3e41_tow lin3e584_row lin3e671_law lin3e690_price lin3e696_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e93_sweep lin3f01_site lin3f02_site lin3f49_tail lin3f81_top lin3xs6_z_f81_top lin3f85_top lin3xs6_z_f85_top lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3i30_ice lin3i30_top lin3xs6_z_i30_top lin3r_rules lin3v17_child lin3xs6_z_v17_child lin3v17_cstep lin3v19_hbot lin3xs6_z_v19_hbot lin3v19_hchild.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e41_tow lin3e671_law lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e786_switch lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3f01_site lin3f02_site lin3e112_cls lin3e714_train lin3xs6_z_e714_train lin3e696_law lin3e93_sweep.
From L3 Require Import lin3e786_switch lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e20_zone lin3e785_join lin3e756_wide.
Import ListNotations.
From L3 Require Import lin3f49_tail lin3e584_row lin3e786_switch lin3e786_test lin3e787_stop lin3e112_cls.
From L3 Require Import lin3e112_cls lin3f02_site lin3f49_tail lin3f85_top lin3xs6_z_f85_top lin3i30_top lin3xs6_z_i30_top lin3v17_child lin3xs6_z_v17_child lin3v17_cstep lin3v19_hbot lin3xs6_z_v19_hbot lin3v19_hchild.
From L3 Require Import lin3v19_hstep.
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
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Definition childOutH n z hh rc cb res (dst:Q*tape) : Prop := endStateM (S n) (childSizeH n z hh rc cb) res dst.
