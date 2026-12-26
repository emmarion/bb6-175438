From L3 Require lin3e11_dom lin3e20_zone lin3e27_geo lin3e302_slope lin3e305_poly lin3e305_room lin3e305_transfer lin3e309_factors lin3e38_lvl lin3e39_inst lin3e39_sz lin3e40_l3 lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e554_source lin3e555_order lin3e566_law lin3e570_row lin3e573_order lin3e596_price lin3e653_start lin3e659_bound lin3e774_residue lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3i23_rows lin3i43_cut lin3w07_sharp lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w17_two lin3w48_pow lin3w48_c_w18_two lin3w48_fast lin3e772_index lin3h78_wide lin3e318_ratio.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e42_fast lin3e39_sz lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e42_fast lin3e653_start lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e20_zone lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e786_switch lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice lin3e227_upper.tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e555_order lin3e573_order lin3e38_lvl lin3e40_w4 lin3e305_room lin3e305_transfer lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3w48_pow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation underN := lin3w48_c_w17_two.underN.
Local Opaque lamT lin3e549_second.basePrice base_power thirdBase KU KL unitR cR lin3e227_upper.tollL Z.pow.
From L3 Require lin3xt7_rows lin3xe6_ap lin3w48_c_w17_two lin3w48_c_w18_two.
(* lin3xt3_floor (written by work/lin3xt3/gen_floor.py): second_low3 (price under the 352 edge) and second_lowA (price at most AP) with the floor (2^18+1)/2^20 of lin3xt7_rows instead of 5/16: the floor only places the date. *)
Local Transparent rowPrice.
Theorem second_low20 k h : (7<=k)%nat -> safeN k 0 h -> lin3xt7_rows.over20N k 0 (S h) (S h/2) -> underN k 0 (S h) (S h/2) ->
 let d:=secondD k in let r:=initialUpper k in
 horizonX k=S h /\ lin3e786_switch.secondToll k=false /\ rowPrice d r (S h)<=AP (dP d) /\ wideMarker d r (S h)=(S h/2)%nat /\
 ((S h mod 2=1)%nat \/ (S h mod 4=2)%nat -> lin3e786_test.secondOK k=true).
Proof.
 intros K A Ov Un d r. pose proof (row_second k K) as R.
 pose proof (lin3xt7_rows.row_over20 k 0 _ _ (S h) (S h/2) K R (half_le _) Ov) as T.
 destruct (lin3w48_c_w17_two.row_under k 0 _ _ (S h) (S h/2) K R (half_le _) Un) as (T3 & Ta & Tt).
 change (valueAt (secondD k) (initialUpper k) (S h) (S h/2)) with (rowPrice (secondD k) (initialUpper k) (S h)) in T,T3,Tt.
 pose proof (computed_second k K) as E. pose proof (proj1 (E h) (second_safe k h K A)) as G.
 assert (U:~(S h<horizonX k)%nat).
 { intro J. pose proof (proj2 (E (S h)) J) as Ac.
   assert (W:rowPrice (secondD k) (initialUpper k) (S h)<=M3K k).
   { unfold rowPrice. rewrite scale3_here,offset3_here. exact (proj2 (lin3e596_price.regular_prices k (S h) (S h/2) ltac:(lia)) Ac). }
   unfold M3K in W. change (dP (secondD k)) with (PL k 2) in T.
   pose proof (Nat2Z.is_nonneg (PL k 2)) as P0.
   pose proof (Z.mul_div_le (4^Z.of_nat (PL k 2)-(12*Z.of_nat (PL k 2)+16)) 4 ltac:(lia)) as Dv.
   revert W T P0 Dv. generalize (rowPrice (secondD k) (initialUpper k) (S h)) ((4^Z.of_nat (PL k 2)-(12*Z.of_nat (PL k 2)+16))/4) (4^Z.of_nat (PL k 2)) (Z.of_nat (PL k 2)).
   clear. intros. lia. }
 assert (J:horizonX k=S h) by lia. split;[exact J|].
 assert (T0:lin3e786_switch.secondToll k=false).
 { unfold lin3e786_switch.secondToll. cbv zeta. rewrite J. apply Z.leb_gt. exact Tt. }
 split;[exact T0|]. split;[exact Ta|]. split.
 - destruct R as (D & El & Ek & _ & Em). apply (lin3w48_c_w17_two.wide_full _ _ _ D);[|exact Ta].
   unfold lin3e573_order.capital. unfold d,r. rewrite Em. exact (Z.lt_le_incl _ _ (massR_pos k 0 ltac:(lia))).
 - unfold lin3e786_test.secondOK. cbv zeta. rewrite T0,J. cbn [orb]. intros [M2|M4].
   + rewrite M2. reflexivity.
   + rewrite M4. rewrite Nat.eqb_refl. unfold lin3e774_residue.scale. rewrite (proj2 (Z.leb_le _ _) T3). rewrite Bool.orb_true_r. reflexivity.
Qed.

Theorem second_lowA20 k h : (7<=k)%nat -> safeN k 0 h -> lin3xt7_rows.over20N k 0 (S h) (S h/2) -> lin3xe6_ap.underAN k 0 (S h) (S h/2) ->
 let d:=secondD k in let r:=initialUpper k in
 horizonX k=S h /\ lin3e786_switch.secondToll k=false /\ rowPrice d r (S h)<=AP (dP d) /\ wideMarker d r (S h)=(S h/2)%nat /\
 ((S h mod 2=1)%nat -> lin3e786_test.secondOK k=true).
Proof.
 intros K A Ov Un d r. pose proof (row_second k K) as R.
 pose proof (lin3xt7_rows.row_over20 k 0 _ _ (S h) (S h/2) K R (half_le _) Ov) as T.
 destruct (lin3xe6_ap.row_underA k 0 _ _ (S h) (S h/2) K R (half_le _) Un) as (Ta & Tt).
 change (valueAt (secondD k) (initialUpper k) (S h) (S h/2)) with (rowPrice (secondD k) (initialUpper k) (S h)) in T,Tt.
 pose proof (computed_second k K) as E. pose proof (proj1 (E h) (second_safe k h K A)) as G.
 assert (U:~(S h<horizonX k)%nat).
 { intro J. pose proof (proj2 (E (S h)) J) as Ac.
   assert (W:rowPrice (secondD k) (initialUpper k) (S h)<=M3K k).
   { unfold rowPrice. rewrite scale3_here,offset3_here. exact (proj2 (lin3e596_price.regular_prices k (S h) (S h/2) ltac:(lia)) Ac). }
   unfold M3K in W. change (dP (secondD k)) with (PL k 2) in T.
   pose proof (Nat2Z.is_nonneg (PL k 2)) as P0.
   pose proof (Z.mul_div_le (4^Z.of_nat (PL k 2)-(12*Z.of_nat (PL k 2)+16)) 4 ltac:(lia)) as Dv.
   revert W T P0 Dv. generalize (rowPrice (secondD k) (initialUpper k) (S h)) ((4^Z.of_nat (PL k 2)-(12*Z.of_nat (PL k 2)+16))/4) (4^Z.of_nat (PL k 2)) (Z.of_nat (PL k 2)).
   clear. intros. lia. }
 assert (J:horizonX k=S h) by lia. split;[exact J|].
 assert (T0:lin3e786_switch.secondToll k=false).
 { unfold lin3e786_switch.secondToll. cbv zeta. rewrite J. apply Z.leb_gt. exact Tt. }
 split;[exact T0|]. split;[exact Ta|]. split.
 - destruct R as (D & El & Ek & _ & Em). apply (lin3w48_c_w17_two.wide_full _ _ _ D);[|exact Ta].
   unfold lin3e573_order.capital. unfold d,r. rewrite Em. exact (Z.lt_le_incl _ _ (massR_pos k 0 ltac:(lia))).
 - unfold lin3e786_test.secondOK. cbv zeta. rewrite T0,J. cbn [orb]. intro M2. rewrite M2. reflexivity.
Qed.

