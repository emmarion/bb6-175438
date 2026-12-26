From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e38_lvl lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_tail lin3e566_law lin3e570_row lin3e653_start lin3e659_bound lin3e684_depth lin3e695_line lin3e714_train lin3e735_plain lin3e768_choose lin3f10_guard lin3f27_fold lin3f27_link lin3f34_entry lin3f34_rows lin3f35_data lin3f56_shape lin3f57_rear lin3f57_third lin3f58_keep lin3f58_third lin3f62_scale.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place lin3e227_upper lin3e659_bound lin3e714_train.
Import ListNotations.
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
From L3 Require Import lin3e42_fast lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e570_row lin3e714_train.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3f34_entry lin3f35_data lin3e684_depth lin3f57_rear.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f56_shape lin3e570_row lin3f27_link lin3e659_bound lin3e566_law lin3e41_fin lin3e768_choose lin3f58_keep lin3f58_third lin3f62_scale lin3e684_depth lin3f34_rows lin3f34_entry lin3f35_data lin3e735_plain lin3e695_line lin3f57_third lin3f57_rear lin3f27_fold lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition thirdCaseLo k fr lo hi :=
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in
 let y:=horizonY k in let m:=thirdLength (horizonX k) in let P:=PL k 3 in
 (m=y /\ frontFits (afterGaps fr (y/2)) y /\ Pnx P+37<=lo+y/2 /\
   hi+(y/2+y/2+3*P+10)+3<=lin3e714_train.limit P)
 \/ (y<m /\ y mod 4<>0 /\ 2*(8*k+64)<=y /\
     (tollL P<=rowPrice d r y)%Z /\ wideMarker d r y+2<=y/2 /\ 0<wideMarker d r (m-1) /\
     afterGaps fr (wideMarker d r (m-1))<>FV /\
     Pnx P+37<=lo+midLow d r y m /\ hi+rowGrow d r y m+3<=lin3e714_train.limit P).
Theorem third_plain_lo k mg fr lo hi :
 7<=k -> rOK mg -> rOK (mg+2) -> 9<=horizonY k -> 64<=lo ->
 thirdCaseLo k fr lo hi -> rowPlain2 mg (thirdRow k) fr lo hi.
Proof.
 intros K M0 M2 U9 Lo H. rewrite (third_row_eq k K). unfold rowOf,rowPlain2.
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
Lemma lift_PL k n : forall i,liftP n (PL k i)=PL k (n+i).
Proof.
 induction n as [|a IH];intro i;[reflexivity|]. cbn [liftP]. change (Pnx (PL k i)) with (PL k (S i)).
 rewrite IH. f_equal. lia.
Qed.
Theorem rear_scale n z : level n=z+7 -> lin3e768_choose.extra (level n)=false -> rearScaleZ n z.
Proof.
 intros Kz E. unfold rearScaleZ. cbv zeta. unfold rearRows. rewrite E.
 replace (level n-7-z) with 0 by lia. unfold shiftRows. rewrite List.app_nil_r.
 cbn [length]. unfold behindRows. rewrite List.map_length,List.seq_length.
 change (Pnx (Pnx (upperP (level n)))) with (PL (level n) 3).
 rewrite lift_PL,price_at. f_equal. lia.
Qed.
