(* lin3xs6_z_f63_eight: lin3f63_eight WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f63_eight. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e38_lvl lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_tail lin3e566_law lin3e570_row lin3e653_start lin3e659_bound lin3e684_depth lin3e695_line lin3e714_train lin3xs6_z_e714_train lin3e735_plain lin3e768_choose lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f34_entry lin3f34_rows lin3f35_data lin3f56_shape lin3xs6_z_f56_shape lin3f57_rear lin3xs6_z_f57_rear lin3f57_third lin3f58_keep lin3f58_third lin3f62_scale.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place lin3e227_upper lin3e659_bound lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e570_row lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e223_place.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e38_lvl lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3f34_entry lin3f35_data lin3e684_depth lin3f57_rear lin3xs6_z_f57_rear.
From L3 Require Import lin3f56_shape lin3xs6_z_f56_shape lin3e570_row lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e566_law lin3e41_fin lin3e768_choose lin3f58_keep lin3f58_third lin3f62_scale lin3e684_depth lin3f34_rows lin3f34_entry lin3f35_data lin3e735_plain lin3e695_line lin3f57_third lin3f57_rear lin3xs6_z_f57_rear lin3f27_fold lin3e653_start lin3e565_tail.
From L3 Require Import lin3f63_eight.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Theorem third_plain_lo k mg fr lo hi :
 7<=k -> (rOK mg /\ (mg<=536870912)%Z) -> rOK (mg+2) -> 9<=horizonY k -> 64<=lo ->
 thirdCaseLo k fr lo hi -> rowPlain2 mg (thirdRow k) fr lo hi.
Proof.
 intros K [M0 Mc] M2 U9 Lo H. rewrite (third_row_eq k K). unfold rowOf,rowPlain2. replace (Z.to_nat (mg-536870912)) with 0 by lia. rewrite !Nat.add_0_l.
 change (dP (d4K k 0 0 0)) with (PL k 3).
 split;[reflexivity|]. split;[exact M0|]. split;[exact M2|].
 split;[exact (regA_PL k 3 ltac:(lia))|]. split;[exact (plain_third k K)|].
 split;[exact (third_money k)|]. split;[exact (third_lined k K)|]. split;[exact U9|].
 split;[intros i I;exact (third_funded k i K I)|]. split;[exact Lo|].
 destruct H as [H|(J & Q & U0 & Toll & H0 & Last & Fr & R1 & R2)];[left;exact H|right].
 split;[exact J|]. split;[exact Q|]. split;[exact (third_rapid k ltac:(lia))|].
 split;[exact (third_clear k (horizonY k) K U0)|].
 split;[exact (third_keep k K J Toll H0 Last)|].
 exact (conj Fr (conj R1 R2)).
Qed.
