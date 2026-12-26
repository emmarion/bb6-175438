(* lin3xs6_z_x04_root: lin3x04_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x04_root. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e105_skel lin3e111_int lin3e17_val lin3e20_zone lin3e223_place lin3e257_measured lin3e259_index lin3e35_hcr lin3e38_lvl lin3e41_tow lin3e504_hist lin3e51_sweepv lin3e525_tick lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e716_rear lin3e718_object lin3e729_slots lin3e786_fields lin3e786_switch lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f17_item lin3xs6_z_f17_item lin3f20_seed lin3xs6_z_f20_seed lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3f54_fee lin3f79_base lin3f80_f54_fee lin3xs6_z_f80_f54_fee lin3i05_turn lin3xs6_z_i05_turn lin3i08_join lin3i42_link lin3xs6_z_i42_link lin3v10_slot lin3v15_empty lin3xs6_z_v15_empty lin3v22_root lin3xs6_z_v22_root.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e17_val lin3e20_zone lin3e35_hcr lin3e38_lvl lin3e41_tow lin3e51_sweepv lin3e105_skel lin3e111_int lin3e223_place lin3e257_measured lin3e504_hist lin3e525_tick lin3e671_law lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e716_rear lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e259_index lin3e695_law lin3e93_sweep.
From L3 Require Import lin3e718_object lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3e696_last lin3e695_law lin3e671_law lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3e35_hcr lin3e786_fields lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e729_slots lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e729_slots lin3e718_object lin3f17_item lin3xs6_z_f17_item lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e671_law lin3e786_fields lin3e786_switch lin3e0_fastphi lin3e223_place lin3e93_sweep.
From L3 Require Import lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e695_law lin3e696_last lin3e716_rear lin3e786_fields lin3f20_seed lin3xs6_z_f20_seed lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e786_switch lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e729_slots lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e714_step lin3xs6_z_e714_step lin3e707_cost.
From L3 Require Import lin3f54_fee.
From L3 Require Import lin3x04_root.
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
Lemma bottom_feeV0 mg P y q s :
 lin3xs6_z_f10_guard.rOK mg -> 128<=P -> lin3f54_fee.feeOK2 P y -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+P+4<=limit P ->
 margin mg (p4 P) KV 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ margin (mg+1) (p4 (Pnx P)) KV 0 (q+P+3) 3 e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L (Fl & Fu & Fr) Q Lim H.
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
 pose proof (lin3e707_cost.small_cost (Pnx P) (q+P) ltac:(unfold Pnx;lia)
   ltac:(pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia));change ((4*Pnx P+16)^2) with (limit (Pnx P));lia)) as S0.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;lia)) as Bp.
 pose proof (Fl (q+P) ltac:(lia)) as A.
 destruct (lin3xs6_z_e714_step.bank_end (mg+1) (p4 (Pnx P)) KE 0 (q+P) a y KV 0 (3+(q+P)) ltac:(lia)
   S0 Bp ltac:(unfold Pnx in Q;lia) ltac:(discriminate) V1 A Fu eq_refl) as (u & F & V).
 rewrite Fr in V.
 assert (O:vobj s (OA (sixGap P::dtsN P) y)=Some u) by (cbn [vobj];rewrite Tr;exact F).
 do 2 eexists. exists u. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
 split;[replace (q+P+3) with (3+(q+P)) by lia;exact V|].
 intro T. rewrite (view_unit [sixGap P] P y T ltac:(lia)). reflexivity.
Qed.
Theorem seed_paid_L mg k q s :
 let C:=lin3e671_law.rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=lin3e259_index.markerAt 2 C in
 let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C ->
 64<=q -> q+P+4<=limit P ->
 margin mg (p4 P) KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ margin mg (p4 P) KV 0 (q+P+4) 3 e /\
  forall B,den (lin3e716_rear.paidRear d r C j B) 0inf=obj (den B 0inf).
Proof.
 intros C d r j P R K NF Y Q V A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 pose proof (lin3f20_seed.full_end k (q+P+1) K NF Y ltac:(fold P;lia)) as E. fold C d r j P in E.
 destruct (lin3xs6_z_f17_item.paid_train mg KE 0 R ltac:(discriminate) P q s L Q ltac:(lia) A) as (a & Tr & Va).
 destruct (lin3xs6_z_f20_seed.unit_alone mg P false s a _ _ (q+P+1) R L ltac:(lia) ltac:(lia) E Tr Va) as (u & O & M).
 do 2 eexists. exists u. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split.
 - replace (q+P+4) with (3+(q+P+1)) by lia. exact M.
 - intro B. unfold lin3e716_rear.paidRear. fold P. change (dP d) with P.
   rewrite (view_unit [sixGap P] P _ B ltac:(lia)). reflexivity.
Qed.
Theorem empty_bottom k y e :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 12<=C -> C mod 4=0 ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) KV 0 (y+P+4) 3 e' /\
  forall T,den (lin3e729_slots.slotRuns P (lin3v15_empty.emptySlot k) T) 0inf=obj (den T 0inf).
Proof.
 intros C P K E L12 M Y Lim A.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (L:128<=P) by lia.
 destruct (lin3v15_empty.empty_slots_zero k K E L12 M) as (Bo & Bf). fold P in Bo.
 destruct (lin3v15_empty.emptySlot k) as [[[n G] [f|]] [g|]] eqn:Es;cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bo,Bf;
  try discriminate.
 destruct Bo as (_ & _ & -> & (Fa & Fb)).
 assert (Fr:rN f=3) by (injection Bf as X;exact X).
 assert (Fee:lin3f54_fee.feeOK2 P f).
 { split;[|exact (conj Fb Fr)]. intros q Q.
   pose proof (lin3e707_cost.small_cost P q L ltac:(unfold limit in Q;lia)). lia. }
 destruct (lin3xs6_z_f80_f54_fee.bottom_fee2 19 P lin3f27_link.FE f y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) L ltac:(discriminate) Fee ltac:(lia) ltac:(lia) A)
  as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[exact Mg|]. intro T. exact (D T).
Qed.
Theorem extra_bottom k U y e :
 let C:=lin3e671_law.rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=lin3e259_index.markerAt 2 C in
 let P:=upperP k in
 7<=k -> ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> 12<=C -> C mod 4=1 ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 20 (p4 (Pnx P)) KV 0 (y+2*P+7) 3 e' /\
  den (lin3e716_rear.paidRear d r C j (lin3e786_fields.rootBottom k U)) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C d r j P K NF Fu L12 M Y Lim A.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (L:128<=P) by lia.
 destruct (seed_paid_L 19 k y e ltac:(lia) K NF Fu ltac:(unfold Pnx in Y;lia) ltac:(fold P;lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
 fold C d r j P in M1,D1.
 destruct (lin3v22_root.root_guard_one2 k C K F L12 M) as (Bg & _). fold P in Bg.
 pose proof (lin3i08_join.bottom_slots k U) as Bs. fold C in Bs.
 rewrite (lin3v10_slot.slots_one k C L12 M) in Bg,Bs. cbv zeta in Bg,Bs. cbn [lin3f54_fee.botGuard2] in Bg.
 destruct Bg as (_ & G6 & Fee).
 destruct (bottom_feeV0 19 P _ (y+P+4) e1 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) L Fee ltac:(lia) ltac:(lia) M1) as (o2 & l2 & e2 & Run2 & M2 & D2).
 do 2 eexists. exists e2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (y+2*P+7) with (y+P+4+P+3) by lia;exact M2|].
 rewrite D1,Bs. rewrite <-D2. reflexivity.
Qed.
