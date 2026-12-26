(* lin3xs6_z_f39_wake: lin3f39_wake WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f39_wake. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e0_fastphi lin3e105_skel lin3e107_cfold lin3e107_sweep lin3e111_int lin3e17_val lin3e51_sweepv lin3e51_wakef lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e740_end lin3xs6_z_e740_end lin3e741_train lin3e93_frz lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e105_skel lin3e107_cfold lin3e107_sweep lin3e111_int lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e51_wakef lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e0_fastphi lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e51_wakef lin3f14_frozen lin3xs6_z_f14_frozen lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e93_sweep.
From L3 Require Import lin3e51_wakef lin3e707_cost lin3e714_train lin3xs6_z_e714_train lin3e714_step lin3xs6_z_e714_step.
From L3 Require Import lin3e741_train lin3e93_frz lin3e98_frz0 lin3e740_end lin3xs6_z_e740_end lin3e707_train lin3e707_cost lin3e111_int lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3f10_guard lin3xs6_z_f10_guard lin3f14_frozen lin3xs6_z_f14_frozen lin3e93_sweep.
From L3 Require Import lin3f39_wake.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Lemma train_after r P h1 q1 p a :
 rOK r -> 128<=P -> p<=P -> 64<=q1 -> q1+p+3<=limit P ->
 margin r (p4 P) KE h1 q1 4 a ->
 exists d,vobjX a (lastTrain P p)=Some d /\
 margin r (p4 P) K1 h1 (q1+p+3) (rN (N.of_nat (finishPay P))) d.
Proof.
 intros R0 L LP Q Y F. pose proof R0 as [R1 _].
 pose proof (big_price P L) as B.
 destruct (bank_marker r (p4 P) KE h1 q1 4 a (6*LpF p) R1
   (small_cost P q1 L ltac:(unfold limit in Y;lia)) B Q ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P LP))) as (d0 & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE h1 p R1 L ltac:(discriminate) LP (S q1) d0 ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S q1+p) L ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (end_false r (p4 P) h1 (S q1+p) u (N.of_nat (finishPay P)) R0 B ltac:(lia) ltac:(lia) Next)
    as (d & O & Good).
 exists d. split.
 - cbn [lastTrain vobjX vobj dtsN vtrain]. rewrite E,Train. exact O.
 - replace (q1+p+3) with (S q1+p+2) by lia. exact Good.
Qed.
