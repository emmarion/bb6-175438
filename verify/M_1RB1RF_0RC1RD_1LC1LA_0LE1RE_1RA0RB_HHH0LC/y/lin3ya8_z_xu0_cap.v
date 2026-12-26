(* lin3ya8_z_xu0_cap: lin3xu0_cap over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e111_marg lin3e137_cnt lin3e35_kap lin3e549_second lin3e653_site lin3e671_law lin3e699_guard lin3e699_pin lin3e712_rest lin3e716_iter lin3e729_caller lin3e93_sweep.
From L3 Require lin3f27_link lin3e555_order lin3e573_order lin3e659_bound lin3e772_index lin3e9_unit.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
From L3 Require Import lin3e653_find.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e653_start lin3e570_row.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e786_switch lin3e83_law.
From L3 Require Import lin3e659_bound lin3e653_find.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_find lin3e653_start.
From L3 Require Import lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require Import lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu0_cap.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt lin3e653_site.fourthAge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lamT kapT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR tollL Z.pow.
Definition cap4E (e:ent) (U I X:Z) : bool := (0<=?X)%Z &&& leZ (mulU (2,0)%Z (mulU (gUe e U I) (eKU e))) (mulD (8,0)%Z (eTD e)).
Local Tactic Notation "entry" reference(E) reference(T) := unfold E,gUe,gDe,direct,entOf;cbn [eMU eLU eMD eLD eKU eKL eTD eTU];rewrite lz,leZ_eq;unfold T,topD,topU,gU,gD;reflexivity.
Local Transparent cR base_power.
End WidthS.
