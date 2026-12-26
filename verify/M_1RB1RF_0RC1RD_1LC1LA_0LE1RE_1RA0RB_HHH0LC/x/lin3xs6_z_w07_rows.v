(* lin3xs6_z_w07_rows: lin3w07_rows WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w07_rows. *)
From L3 Require lin3e20_zone lin3e227_upper lin3e38_lvl lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_seed lin3e565_tail lin3e566_law lin3e570_block lin3e570_row lin3e653_start lin3e659_bound lin3e695_drop lin3e695_line lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e722_price lin3e725_tag lin3e729_caller lin3e735_plain lin3e735_read lin3f10_guard lin3xs6_z_f10_guard lin3f26_generic lin3f27_link lin3xs6_z_f27_link lin3f34_rows lin3f56_lean lin3f56_rear lin3xs6_z_f56_rear lin3f56_shape lin3xs6_z_f56_shape lin3f57_rear lin3xs6_z_f57_rear lin3f57_third lin3f58_keep lin3f58_third lin3f62_scale lin3f63_eight lin3xs6_z_f63_eight lin3i43_slots lin3i49_form lin3xs6_z_i49_form lin3w07_rowp lin3xs6_z_w07_rowp.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e695_drop.
From L3 Require Import lin3e42_fast lin3e722_price lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e565_seed lin3e570_row lin3e570_block lin3e714_train lin3xs6_z_e714_train lin3e725_tag lin3e722_price.
From L3 Require Import lin3f26_generic.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e725_tag.
From L3 Require Import lin3e729_caller lin3f26_generic lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3e20_zone lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3f56_rear lin3xs6_z_f56_rear lin3f57_rear lin3xs6_z_f57_rear.
From L3 Require Import lin3f56_shape lin3xs6_z_f56_shape lin3e570_row lin3e695_drop lin3f27_link lin3xs6_z_f27_link lin3f26_generic lin3e659_bound lin3e729_caller lin3f56_rear lin3xs6_z_f56_rear lin3f56_lean lin3e716_iter lin3e735_read lin3e725_tag lin3e566_law lin3e41_fin lin3f58_keep lin3f58_third lin3f62_scale lin3f34_rows lin3e735_plain lin3e695_line lin3f57_third lin3f57_rear lin3xs6_z_f57_rear lin3e653_start lin3e565_tail.
From L3 Require Import lin3e735_read lin3e725_tag lin3f63_eight lin3xs6_z_f63_eight lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3w07_rows.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FV := lin3f27_link.FV.
Theorem pair_cut_guard mg d r u m fr lo hi :
 let P:=dP d in
 rOK mg -> rOK (mg+2) -> RegA P -> lin3e725_tag.plainRow d r -> (4*dM d<=4^Z.of_nat P)%Z -> linedUp d ->
 9<=u -> u<m -> (forall i,i<u -> rowFund d r i) -> u mod 4=0 ->
 paidOK d r u -> midOK d r u -> leanOK d r u -> row_guards d r u (u/2) (m-u) ->
 afterGaps fr (wideMarker d r (m-1))<>FV ->
 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo+midLow d r u m -> hi+rowGrow d r u m+3<=limit P ->
 lin3xs6_z_w07_rowp.rowGuardP mg d r u m (returnFields d r u) fr lo hi.
Proof.
 intros P R0 R2 R A M Ln U9 Um Fund Nz Hp Hm He Gd Fr Lo Mid Hi.
 pose proof (proj1 (proj1 R)) as L976.
 pose proof (pair_slot_returned d r u R A M U9 Nz Fund) as PS. fold P in PS.
 unfold lin3xs6_z_w07_rowp.rowGuardP. cbv zeta.
 destruct (m-u) as [|a] eqn:Et;[lia|]. cbn [savedCount midFront].
 replace (u+a) with (m-1) by lia.
 split;[exact R0|]. split;[exact R2|]. split;[fold P;lia|]. split;[exact Ln|]. split;[lia|].
 split;[exact Hp|]. split;[exact Hm|]. split;[exact He|]. split;[exact Gd|].
 split. { pose proof (lin3e725_tag.emitted_tags d r (m-1) A) as E. replace (S (m-1)) with m in E by lia. exact E. }
 split;[exact Fr|]. split;[exact PS|exact (conj Lo (conj Mid Hi))].
Qed.
Theorem third_guard3 k mg fr lo hi :
 7<=k -> (rOK mg /\ (mg<=536870912)%Z) -> rOK (mg+2) -> 9<=horizonY k -> 64<=lo -> thirdCase3 k fr lo hi ->
 lin3xs6_z_w07_rowp.rowGuard3 mg (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))
   (returnFields (d4K k 0 0 0) (thirdValue k 0) (horizonY k)) fr lo hi.
Proof.
 intros K Ms M2 U9 Lo H. pose proof (proj1 Ms) as M0.
 assert (Old:lin3f63_eight.thirdCaseLo k fr lo hi ->
   lin3xs6_z_w07_rowp.rowGuard3 mg (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))
     (returnFields (d4K k 0 0 0) (thirdValue k 0) (horizonY k)) fr lo hi).
 { intro TC. pose proof (lin3xs6_z_f63_eight.third_plain_lo k mg fr lo hi K Ms M2 U9 Lo TC) as G.
   rewrite (lin3f58_third.third_row_eq k K) in G. unfold rowOf in G.
   left. exact (lin3xs6_z_f56_rear.row_plain _ _ _ _ _ _ _ _ _ (lin3xs6_z_f57_rear.row_plain2 _ _ _ _ _ G)). }
 destruct H as [H|(J & U0 & Toll & H0 & Last & Fr & R1 & R2)];[exact (Old (or_introl H))|].
 destruct (Nat.eq_dec (horizonY k mod 4) 0) as [Q|Q].
 - right.
   assert (R:RegA (dP (d4K k 0 0 0))) by exact (lin3e42_fast.regA_PL k 3 ltac:(lia)).
   pose proof (lin3e735_plain.plain_third k K) as A. pose proof (lin3f58_third.third_money k) as M.
   pose proof (lin3f57_third.third_rapid k ltac:(lia)) as Rp.
   destruct (lin3f56_lean.lean_triple _ _ (horizonY k) A Rp ltac:(lia) (lin3f62_scale.third_clear k (horizonY k) K U0))
     as (Hp & Hm & He).
   pose proof (lin3f57_rear.guards_from_keep _ _ (horizonY k) (thirdLength (horizonX k)-horizonY k) A Rp
     (lin3e735_read.marker_room (d4K k 0 0 0) R M) ltac:(lia) (lin3f58_third.third_funded k (horizonY k-1) K ltac:(lia))
     (lin3f58_keep.third_keep k K J Toll H0 Last)) as Gd.
   exact (pair_cut_guard mg (d4K k 0 0 0) _ _ _ fr lo hi M0 M2 R A M (lin3e695_line.third_lined k K) U9 J
     (fun i I=>lin3f58_third.third_funded k i K I) Q Hp Hm He Gd Fr Lo ltac:(replace (Z.to_nat (mg-536870912)) with 0 by (clear -Ms;lia);exact R1) R2).
 - apply Old. right. exact (conj J (conj Q (conj U0 (conj Toll (conj H0 (conj Last (conj Fr (conj R1 R2)))))))).
Qed.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
