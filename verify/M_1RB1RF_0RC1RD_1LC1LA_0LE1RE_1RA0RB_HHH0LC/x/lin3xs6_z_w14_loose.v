(* lin3xs6_z_w14_loose: lin3w14_loose WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w14_loose. *)
From L3 Require lin3e221_loop lin3e35_kap lin3e671_law lin3e695_law lin3e699_guard lin3e699_pin lin3e787_stop lin3e83_law lin3i09_last lin3v04_band lin3v19_hbot lin3xs6_z_v19_hbot lin3w14_stop lin3xs6_z_w14_stop lin3x04_exits lin3xs6_z_x04_exits lin3x04_stop lin3xs6_z_x04_stop.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e695_law lin3e671_law.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e83_law lin3e35_kap lin3e787_stop lin3e699_guard lin3e699_pin.
From L3 Require Import lin3e695_law.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e787_stop.
From L3 Require Import lin3v19_hbot lin3xs6_z_v19_hbot lin3w14_stop lin3xs6_z_w14_stop.
From L3 Require Import lin3w14_loose.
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
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Theorem child_stop_merge_loose n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3v04_band.fullBand k q -> rootFirst k (lin3e671_law.rootDate k) -> ~tightRoot k ->
 childStopH n MergeTwo (20+4*q) (3*PK k+8).
Proof.
 intros k q Ek K4 B First Nt. assert (K7:7<=k) by lia.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek (le_n _)) as U4.
 refine (stopH_of_T n _ _ _ First Nt (stopT_of_exit n MergeTwo (20+4*q) (3*PK k+8) K7 ltac:(fold k;lia) _ First
   (lin3xs6_z_x04_exits.merge_exit n K7 K4 B U4) U4)).
 apply (lin3i09_last.two_marker k q K7 eq_refl).
 pose proof (proj1 B) as X. cbv zeta in X.
 assert (M0:(0<=lin3e699_pin.measured k q)%Z).
 { destruct (Z_le_gt_dec 0 (lin3e699_pin.measured k q)) as [H|H];[exact H|].
   pose proof (Z.pow_nonneg 2 (pK k) ltac:(lia)). exfalso. destruct B as [_ B2]. cbv zeta in B2. lia. }
 lia.
Qed.
