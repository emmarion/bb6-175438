(* lin3xs6_z_w41_root: lin3w41_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w41_root. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e17_val lin3e20_zone lin3e223_place lin3e257_measured lin3e259_index lin3e35_hcr lin3e504_hist lin3e51_sweepv lin3e525_tick lin3e671_law lin3e695_law lin3e696_last lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e716_rear lin3e718_object lin3e723_train lin3e729_slots lin3e786_fields lin3e786_switch lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3f79_base lin3h97_link lin3xs6_z_h97_link lin3i05_turn lin3xs6_z_i05_turn lin3i08_join lin3i24_pair lin3xs6_z_i24_pair lin3i24_root lin3xs6_z_i24_root lin3x04_root lin3xs6_z_x04_root.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e51_sweepv lin3e105_skel lin3e111_int lin3e223_place lin3e257_measured lin3e504_hist lin3e525_tick lin3e671_law lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e716_rear lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e259_index lin3e695_law lin3e93_sweep.
From L3 Require Import lin3e718_object lin3e93_sweep.
From L3 Require Import lin3e696_last lin3e695_law lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e35_hcr lin3e786_fields lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e729_slots lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e729_slots lin3e718_object lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e671_law lin3e786_fields lin3e786_switch lin3e0_fastphi lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e695_law lin3e696_last lin3e716_rear lin3e786_fields lin3e93_sweep.
From L3 Require Import lin3e786_switch lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e729_slots lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e714_step lin3xs6_z_e714_step lin3e707_cost.
From L3 Require Import lin3w41_root.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Lemma bottom_pairV0 mg P y g q s :
 lin3xs6_z_f10_guard.rOK mg -> 128<=P -> lin3h97_link.pairOK P y g -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin mg (p4 P) KV 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ margin (mg+1) (p4 (Pnx P)) K1 1 (q+3*P+6) 3 e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (([Ya Yb] & Yr) & Pb & Ch & Rb) Q Lim H.
 assert (R:(1<=mg)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R0;lia).
 assert (Q64:64<=q) by (unfold Pnx in Q;lia).
 pose proof (big_price P L) as Y0.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E. lia. }
 destruct G as [Ga Gb].
 pose proof (lin3e707_cost.small_cost P q L ltac:(unfold limit in Lim;lia)) as S1.
 destruct (lin3xs6_z_i05_turn.turn_v mg (p4 P) 0 q s (sixGap P) R0 ltac:(lia) Q64 H ltac:(lia) ltac:(lia)) as (b0 & E0 & V0).
 unfold sixGap in V0. rewrite six_res in V0. fold (sixGap P) in E0.
 destruct (lin3xs6_z_e714_train.scale_six mg P KE 0 P ltac:(lia) L ltac:(discriminate) (le_n _) q b0 ltac:(lia) ltac:(lia) V0) as (a & Tr0 & Va).
 assert (Tr:vtrain s (sixGap P::dtsN P)=Some a) by (cbn [vtrain];rewrite E0;exact Tr0).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P) 2 a R0 (p4_nonneg P) ltac:(lia) Va) as V1.
 pose proof (lin3e707_cost.small_cost P (q+P) L ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Bp.
 destruct (lin3xs6_z_e714_step.bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P) a y KV 0 (3+(q+P)) ltac:(lia)
   ltac:(lia) Bp ltac:(lia) ltac:(discriminate) V1 ltac:(lia) ltac:(lia) eq_refl) as (b & O & F).
 rewrite Yr in F. replace (3+(q+P)) with (q+P+3) in F by lia.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 assert (WE:lin3e723_train.wideEnough P (q+P+3)) by (unfold lin3e723_train.wideEnough;lia).
 destruct (lin3xs6_z_i24_pair.word_plain (mg+1) P (q+P+3) b g ltac:(lia) Ch WE ltac:(lia) Pb F) as (e & X & K).
 rewrite Rb in K.
 assert (O':vobj s (OA (sixGap P::dtsN P) y)=Some b) by (cbn [vobj];rewrite Tr;exact O).
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O') (lin3f79_base.vobjXC_okL _ _ _ X))|].
 split;[replace (q+3*P+6) with (q+P+3+2*P+3) by lia;exact K|].
 intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),lin3h97_link.frozen_view. reflexivity.
Qed.
Theorem extra_bottom3 k U y e :
 let C:=lin3e671_law.rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=lin3e259_index.markerAt 2 C in
 let P:=upperP k in
 7<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 12<=C -> C mod 4=3 ->
 Pnx P+36<=y -> y+4*P+16<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) K1 1 (y+4*P+10) 3 e' /\
  den (lin3e716_rear.paidRear d r C j (lin3e786_fields.rootBottom k U)) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C d r j P K NF Fu L12 M Y Lim A.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 destruct (lin3i24_root.third_facts k C K F L12 M) as (L & Pair). fold P in Pair.
 destruct (lin3xs6_z_x04_root.seed_paid_L 19 k y e ltac:(lia) K NF Fu ltac:(unfold Pnx in Y;lia) ltac:(fold P;lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
 fold C d r j P in M1,D1.
 pose proof (lin3i08_join.bottom_slots k U) as Bs. fold C in Bs.
 rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 M) in Bs. fold P in Bs.
 destruct (bottom_pairV0 19 P _ _ (y+P+4) e1 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) L Pair ltac:(lia) ltac:(lia) M1) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 2 eexists. exists e2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (y+4*P+10) with (y+P+4+3*P+6) by lia;exact M2|].
 rewrite D1,Bs. cbn [lin3e729_slots.slotRuns]. rewrite <-D2. reflexivity.
Qed.
