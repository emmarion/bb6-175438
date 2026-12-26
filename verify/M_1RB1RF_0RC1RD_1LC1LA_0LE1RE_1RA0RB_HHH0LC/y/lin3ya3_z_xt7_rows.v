(* lin3ya3_z_xt7_rows: lin3xt7_rows over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e111_marg lin3e137_cnt lin3e227_upper lin3e35_kap lin3e549_second lin3e653_site lin3e671_law lin3e699_guard lin3e699_pin lin3e712_rest lin3e716_iter lin3e729_caller lin3e93_sweep lin3f27_link.
From L3 Require lin3e555_order lin3e573_order lin3e659_bound lin3e9_unit lin3w48_c_w17_two lin3w48_c_w17_two lin3e653_find.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
From L3 Require Import lin3e42_fast lin3e39_sz lin3e786_switch.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e570_row.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e20_zone lin3e27_geo.
From L3 Require Import lin3e39_inst lin3e786_switch lin3e83_law.
From L3 Require Import lin3e659_bound.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
From L3 Require Import lin3e653_start lin3e20_zone.
From L3 Require Import lin3e786_switch lin3e786_test.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_start.
From L3 Require Import lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4 lin3e305_room lin3e305_transfer lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require Import lin3w48_c_w18_two lin3ya0_z_w48_c_w18_two lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3e565_tail lin3e41_fin.
From Coq Require Import Bool.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt7_rows.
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
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice lin3e227_upper.tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation underN := lin3w48_c_w17_two.underN.
Local Opaque lamT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR lin3e227_upper.tollL Z.pow.
Local Opaque kapLv.
Local Opaque kapT.
Local Transparent rowPrice.
Local Transparent cR base_power.
Definition over20T (k j:nat) (U I X:Z) : bool := (0<=?X) && leS (mulU (2^18+1,0) (topU j X)) (mulD (2^20,0) (mulD (gD j U I) (kL k j))).
Theorem over20_test k j u i U I X : (7<=k)%nat -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> over20T k j U I X=true -> over20N k j u i.
Proof.
 intros K EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0. unfold over20N.
 assert (N:0<=lamT (S j)*cR j*base_power k).
 { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[apply lam0|apply p2n]|apply p2n]. }
 apply (leS_bounds _ _ _ _ (mulU_ok (2^18+1) _ _ _ ltac:(lia) N (lit_ub (2^18+1) 0 ltac:(lia) ltac:(lia)) (topU_ok k j X X0 EX))
   (mulD_ok (2^20) _ _ _ (lit_lb (2^20) 0 ltac:(lia) ltac:(lia)) (mulD_ok _ _ _ _ (gD_ok j u i U I L EU EI) (kL_ok k j K))) T).
Qed.
End WidthS.
