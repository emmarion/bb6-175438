(* lin3ya8_z_exv_two2: lin3exv_two2 over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e111_marg lin3e137_cnt lin3e35_kap lin3e41_fin lin3e549_second lin3e565_tail lin3e653_site lin3e671_law lin3e699_guard lin3e699_pin lin3e712_rest lin3e716_iter lin3e729_caller lin3e93_sweep.
From L3 Require lin3exv_rows lin3exv_edge lin3exv_dates.
From L3 Require lin3f68_mark.
From L3 Require lin3w48_c_w12_level lin3w12_rowg lin3f27_link lin3e555_order lin3e566_law lin3e573_order lin3e659_bound lin3e772_index lin3e9_unit lin3w07_sharp.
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
From L3 Require lin3ya0_width.
From L3 Require Import lin3exv_two2.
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
Local Transparent cR base_power.
Local Opaque cR base_power.
Local Open Scope nat_scope.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation FE := lin3f27_link.FE.
Local Transparent cR base_power.
Definition under2T (k j:nat) (U I X:Z) : bool := (0<=?X)%Z && leS (mulU (1024,0)%Z (mulU (gU j U I) (kU k j))) (mulD (2047,0)%Z (topD j X)).
Local Open Scope Z_scope.
Theorem row_under2 k j d r u i U I X : (7<=k)%nat -> isRow k j d r -> pK k=X -> Z.of_nat u=U -> Z.of_nat i=I -> (i<=u)%nat -> under2T k j U I X=true ->
 1024*valueAt d r u i<=2047*4^Z.of_nat (dP d).
Proof.
 intros K R EX EU EI L T. apply andb_prop in T. destruct T as [X0 T]. apply Z.leb_le in X0.
 pose proof (KU_nn k j ltac:(lia) (lin3w07_sharp.base_big k K)) as K0. pose proof (gain_nn (lamT (S j)) u i (lamT_ge (S j))) as G0.
 assert (N:1024*(gainAt (lamT (S j)) u i*KU k j)<=2047*topN k j).
 { apply (leS_bounds _ _ _ _ (mulU_ok 1024 _ _ _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ G0 K0) (lit_ub 1024 0 ltac:(lia) ltac:(lia))
   (mulU_ok _ _ _ _ G0 K0 (gU_ok j u i U I L EU EI) (kU_ok k j K)))
   (mulD_ok _ _ _ _ (lit_lb 2047 0 ltac:(lia) ltac:(lia)) (topD_ok k j X X0 EX)) T). }
 pose proof (mass_up k j _ 1024 2047 K ltac:(lia) G0 N) as M.
 rewrite <-(lin3exv_rows.row_mass_at k j d r u i R L) in M. rewrite (proj1 (proj2 (proj2 (proj2 R)))).
 pose proof (kap_all k (S j) ltac:(lia)) as Kp. pose proof (lamT_ge (S j)) as Lm.
 revert M Kp Lm. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))) (lamT (S j)) (kapT k (S j)). clear. intros x Y l kp M Kp Lm.
 assert (A:(l-1)*(1024*x)<=(l-1)*(2047*Y)) by lia. apply Z.mul_le_mono_pos_l in A;lia.
Qed.
Local Open Scope nat_scope.
Section Two.
Variables (k:nat) (X U:Z).
Hypothesis K : 7<=k.
Hypothesis EX : pK k=X.
Hypothesis E2 : Z.of_nat (horizonX k)=U.
Hypothesis M4 : horizonX k mod 4=0.
Hypothesis Bg : 20<=horizonX k.
Local Notation d := (lin3e41_fin.d4K k 0 0 0).
Local Notation r := (lin3e566_law.thirdValue k 0).
Local Notation h := (lin3e565_tail.thirdLength (horizonX k)).
Lemma half2 : Z.of_nat (horizonX k/2)=(U/2)%Z. Proof. rewrite Nat2Z.inj_div,E2. reflexivity. Qed.
Lemma link2 : lin3exv_edge.linked k 1 (rowPrice (secondD k) (initialUpper k) (horizonX k)) (valueAt d r h 0).
Proof. exact (lin3exv_dates.extra_row k 0 _ _ _ _ _ K (row_second k K) (row_third k K) M4 ltac:(clear - Bg;lia)). Qed.
Theorem saved_by_price : under2T k 0 U (U/2) X=true -> 0<wideMarker d r h.
Proof.
 intro T. pose proof (row_under2 k 0 _ _ (horizonX k) (horizonX k/2) _ _ X K (row_second k K) EX E2 half2 (half_le _) T) as V.
 change (dP (secondD k)) with (PL k 2) in V. pose proof (lin3exv_edge.below_small k 1 K) as Bs.
 assert (X0:(0<4^Z.of_nat (PL k 2))%Z) by (apply Z.pow_pos_nonneg;clear;lia).
 assert (H:(rowPrice (secondD k) (initialUpper k) (horizonX k)+lin3exv_edge.below k 1<2*4^Z.of_nat (PL k 2))%Z) by (change (rowPrice (secondD k) (initialUpper k) (horizonX k)) with (valueAt (secondD k) (initialUpper k) (horizonX k) (horizonX k/2));clear - V Bs X0;lia).
 apply lin3f68_mark.marker_pos;[|exact (lin3exv_edge.edge_saved k 1 _ _ K link2 H)].
 apply Nat.div_str_pos. split;[lia|]. unfold lin3e565_tail.thirdLength. apply Nat.div_le_lower_bound;clear - Bg;lia.
Qed.
End Two.
End WidthS.
