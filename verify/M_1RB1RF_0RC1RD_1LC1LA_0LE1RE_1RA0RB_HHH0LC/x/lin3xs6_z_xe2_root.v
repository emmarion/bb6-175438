(* lin3xs6_z_xe2_root: lin3xe2_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xe2_root. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e786_test lin3e83_law lin3ex4_pass lin3xs6_z_ex4_pass lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i08_join lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3i48_level lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3r_rules lin3v05_end lin3v08_fold lin3xs6_z_v08_fold lin3v10_fold lin3v10_gen lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v15_empty lin3xs6_z_v15_empty lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v18_facew lin3xs6_z_v18_facew lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w22_mid lin3w23_marker lin3w35_face lin3xs6_z_w35_face lin3w43_face lin3xs6_z_w43_face lin3w43_step lin3xs6_z_w43_step lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3w48_c_w17_rest lin3xs6_z_w48_c_w17_rest lin3w48_c_w18_low lin3xs6_z_w48_c_w18_low lin3w48_c_w18_pinch lin3xs6_z_w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w29_pinch lin3xs6_z_w48_c_w29_pinch lin3w48_c_w35_fold lin3xs6_z_w48_c_w35_fold lin3w48_c_w43_level lin3xs6_z_w48_c_w43_level lin3w54_face lin3xs6_z_w54_face lin3w54_wlevel lin3xs6_z_w54_wlevel lin3x05_case lin3x05_cross lin3xs6_z_x05_cross lin3x05_shape lin3x47_root lin3xs6_z_x47_root lin3x47_step lin3xs6_z_x47_step lin3xe2_rows lin3xs6_z_xe2_rows lin3xe2_num lin3xs6_z_xe2_num lin3xe2_face lin3xs6_z_xe2_face lin3v15_empty lin3xs6_z_v15_empty lin3v15_root lin3xs6_z_v15_root lin3v15_faceg lin3xs6_z_v15_faceg lin3v10_fold lin3v10_gen lin3v13_link lin3xs6_z_v13_link lin3v18_second lin3v16_mfour lin3xs6_z_v16_mfour lin3x01_empty lin3xs6_z_x01_empty lin3x01_last lin3xs6_z_x01_last lin3w01_gen lin3w01_seed lin3w13_rootg lin3w48_c_z01_wide lin3xs6_z_w48_c_z01_wide lin3w48_c_w29_pinch lin3xs6_z_w48_c_w29_pinch lin3i47_put lin3w23_marker lin3ex4_pass lin3xs6_z_ex4_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e670_initial lin3e695_law lin3e696_last lin3e696_law.
From L3 Require Import lin3e699_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e699_guard lin3e696_law lin3e671_law.
From L3 Require Import lin3e223_place lin3e83_law.
From L3 Require Import lin3e504_hist lin3e716_iter.
From L3 Require Import lin3e91_chain lin3b2_rle lin3e35_kap lin3e137_cnt.
From L3 Require Import lin3xe2_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation profile := lin3e584_row.profile.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3xs6_z_w48_c_w12_level.levelT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation restT := lin3xs6_z_w48_c_w17_rest.restT.
Local Notation rowFs := lin3w48_c_w13_fold.rowFs.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation F1 := lin3f27_link.F1.
Local Notation uT := lin3v08_fold.uT.
Local Notation rowsE := lin3w54_face.rowsE.
Local Open Scope nat_scope.
Local Notation secondIs := lin3xs6_z_xe2_num.secondIs.
Local Notation okTail := lin3xe2_rows.okTail.
Local Notation rowsV := lin3xe2_face.rowsV.
Local Notation emptySlot := lin3v15_empty.emptySlot.
Section Any.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Definition rootIs (w2:lin3f27_fold.rowD) (mm u0 h:nat) (sv:lin3e257_budget.fields) : Prop :=
 rootCase k C /\ C<=u0<=S C /\ u0<q /\ h<=u0/2+1 /\
 (forall U ws T,U=lin3f27_fold.rowsRuns ws T -> lin3e787_visit.lastRear k U=
   rearAfter d r u0 h (S (q-u0)) (lin3e729_slots.slotRuns (dP d) sv (lin3f27_fold.rowsRuns (w2::ws) T))) /\
 (forall fr lo hi,fr<>lin3f27_link.FV -> Pnx (dP d)+39<=lo -> hi+lin3f27_link.rowGrow d r u0 mm+3<=lin3e714_train.limit (dP d) ->
   lin3xs6_z_v13_link.rowGuardV 9%Z d r u0 h mm sv (fr,3) lo hi) /\
 (exists f,lin3i42_link.botG (lin3f27_link.FE,3) sv=(f,3)) /\
 lin3f27_link.rowGrow d r u0 mm<=lin3f27_link.rowGrow d r C mm+1.
Definition readIs (M:Z) (fr:lin3f27_link.front) (qe mm:nat) : Prop :=
 (mm=S q /\ lin3xs6_z_v15_faceg.lastPass n M fr qe) \/
 (mm=S (S q) /\ forall U (c:Q*tape),lin3e787_site.siteAt n U c -> exists mid,c -[tm]->+ mid /\
   lin3i03_meter.metAt M (S n) (lin3xs6_z_h97_link.frontS 9 (upperP k) fr (qe+wideMarker d r (S q)))
    (den (lin3e716_rear.putRear d r (S q) (wideMarker d r q) (lin3e787_visit.lastRear k U))) mid).
Theorem pass_any w2 mm u0 h sv M fr qe : rootIs w2 mm u0 h sv -> readIs M fr qe mm -> lin3xs6_z_xe2_face.stopPassV n z M fr qe u0 sv mm h w2.
Proof.
 intros (_ & _ & Uq & _ & Rr & _) Rd. unfold lin3xs6_z_xe2_face.stopPassV. cbv zeta. intros U w R c Site EU.
 pose proof (Rr U _ _ EU) as Rear. unfold lin3xs6_z_v15_faceg.passedG. cbv zeta. unfold lin3xe2_face.rowsV.
 destruct Rd as [(-> & LP)|(-> & LP)];destruct (LP U c Site) as (mid & Run & At);exists mid;(split;[exact Run|]).
 - replace (S q-u0) with (S (q-u0)) by lia. rewrite <-Rear.
   replace (savedCount d r u0 h (S (q-u0))) with (wideMarker d r q) by (unfold savedCount;replace (u0+(q-u0)) with q by lia;reflexivity). exact At.
 - match type of Rear with _=rearAfter ?d ?r ?u0 ?m0 _ ?B => destruct (lin3i47_put.put_rear d r u0 m0 q B ltac:(lia)) as (Ew & Es) end.
   rewrite Es,<-Ew,<-Rear. exact At.
Qed.
Theorem rows_step (src:Q*tape) U2 f2 w2 mm u0 h sv M fr qe h' fs :
 secondIs k U2 f2 w2 -> okTail k z -> rootIs w2 mm u0 h sv -> readIs M fr qe mm -> lin3ex4_pass.sizeP n z M fr qe h' ->
 (forall f,lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upperP k)) (f,3) (rowsV k z w2) fs) -> (forall g,fst (List.last fs g)=lin3f27_link.F1) ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros (_ & S2 & _ & G2 & _) Ok Rt Rd Sz Rows Fl Start Nx. assert (K:7<=k) by lia. assert (N4:4<=n) by (unfold level in Kz;lia).
 assert (Mm:S q<=mm<=S (S q)) by (destruct Rd as [(-> & _)|(-> & _)];lia).
 pose proof (pass_any _ _ _ _ _ _ _ _ Rt Rd) as Pass.
 destruct Rt as (Rc & U0 & Uq & Hh & _ & Gd & (f & Fr) & Gn). destruct Sz as (Nf & Hh' & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3xs6_z_w11_size.stop_sizes n z qe h' mm Kz Hh' Mm W1 W2) as (S1 & S3 & _).
 assert (Lg:lin3f27_fold.rowsGrow (rowsV k z w2)<=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)).
 { unfold lin3xe2_face.rowsV. change (w2::lin3xe2_rows.tailX k z) with ([w2]++lin3xe2_rows.tailX k z). rewrite lin3xe2_rows.grow_app.
   pose proof (lin3xe2_rows.tail_grow k z K Ok) as Tg. unfold lin3i48_shape.rowsOf.
   change (lin3i48_shape.secondRow k::lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) with ([lin3i48_shape.secondRow k]++lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z).
   rewrite lin3xe2_rows.grow_app. exact (Nat.add_le_mono _ _ _ _ G2 Tg). }
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (lin3i08_join.root_scale k) as Ed.
 pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM.
 assert (Gv:lin3xs6_z_xe2_face.guardsV n z fr qe u0 sv mm h w2 (qe-(2*(3+z)+1)) qe
   (qe+lin3f27_link.rowGrow d r u0 mm+lin3f27_fold.rowsGrow (rowsV k z w2)) fs).
 { unfold lin3xs6_z_xe2_face.guardsV. cbv zeta. split;[lia|]. split;[exact Hh|]. split;[exact Nf|].
   split;[apply Gd;[exact Nf|rewrite Ed;clear - S1 Rf;lia|rewrite Ed;clear - S3 Lu Gn;lia]|].
   split;[|split;[apply le_n|split;[clear - S1;lia|apply Fl]]].
   rewrite Fr. apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ (Rows f)).
   - rewrite lin3xe2_face.rowsV_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   - clear - S3 Lu LM Lg Gn. lia. }
 exact (lin3xs6_z_xe2_face.face_stepV n0 z M fr qe u0 sv mm h w2 src _ _ _ _ Kz N4 Z1 Zb (conj (lin3xe2_rows.tail_entry k z Kz Ok) (conj S2 Rc)) Ok Pass Gv
  (lin3xs6_z_xe2_face.front_bandV n z fr qe u0 sv mm h w2 _ _ _ _ _ Kz U0 Mm Lg Gv V1 V2 Q1 Q2) Cap Start Nx).
Qed.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma markA : 0<wideMarker d r q. Proof. exact (lin3w23_marker.last_marker k ltac:(lia) P64). Qed.
Lemma second_rear U2 f2 w2 : secondIs k U2 f2 w2 ->
 (rootFirst k C -> forall U ws T,U=lin3f27_fold.rowsRuns ws T -> lin3e787_visit.lastRear k U=
   rearAfter d r C (mk2 C) (S (q-C)) (lin3e729_slots.slotRuns (dP d) (lin3e720_land.slots k C) (lin3f27_fold.rowsRuns (w2::ws) T))) /\
 (rootEmpty k C -> forall U ws T,U=lin3f27_fold.rowsRuns ws T -> lin3e787_visit.lastRear k U=
   rearAfter d r (S C) (S (mk2 C)) (S (q-S C)) (lin3e729_slots.slotRuns (dP d) (emptySlot k) (lin3f27_fold.rowsRuns (w2::ws) T))).
Proof.
 intros (_ & _ & _ & _ & _ & W). assert (K:7<=k) by lia. pose proof (lin3v10_gen.horizon_call k K) as Hx.
 destruct W as [(-> & Tl)|(-> & Tl & Ok)];split;intros Rt U ws T EU.
 - exact (lin3v10_fold.rear_rows2 k U ws T Rt Tl Hx EU).
 - exact (lin3v15_empty.empty_rear k U ws T K Rt Tl Hx EU).
 - exact (lin3v18_second.rear_rows_low k U ws T Rt Tl Hx Ok EU).
 - exact (lin3v18_second.empty_rear_low k U ws T K Rt Tl Hx Ok EU).
Qed.
Lemma grow_step u mm : S (S u)<mm -> lin3f27_link.rowGrow d r (S u) mm<=lin3f27_link.rowGrow d r u mm+1.
Proof. destruct mm as [|p];intro H;[lia|]. exact (lin3w48_c_w29_pinch.grow_next d r u p ltac:(lia)). Qed.
Lemma frontA : exists f,lin3i42_link.botG (lin3f27_link.FE,3) (lin3e720_land.slots k C)=(f,3).
Proof. exact (lin3w48_c_w18_pinch.root_front k C ltac:(lia) (lin3e671_law.root_date k ltac:(lia)) ltac:(clear - Big;lia)). Qed.
Lemma frontB : rootEmpty k C -> exists f,lin3i42_link.botG (lin3f27_link.FE,3) (emptySlot k)=(f,3).
Proof. intro Em. destruct (lin3v15_empty.empty_slots k ltac:(lia) Em ltac:(clear - Big;lia)) as (_ & [(_ & E)|(_ & E)]);eexists;exact E. Qed.
Theorem root_first U2 f2 w2 mm : secondIs k U2 f2 w2 -> rootFirst k C -> mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q)) -> rootIs w2 mm C (mk2 C) (lin3e720_land.slots k C).
Proof.
 intros W First Mm. assert (K:7<=k) by lia. destruct (lin3v13_root.root_layersV k K markA First) as (Cq & _).
 split;[left;exact First|]. split;[lia|]. split;[exact Cq|]. split;[exact (lin3v10_fold.marker_half C)|].
 split;[exact (proj1 (second_rear _ _ _ W) First)|]. split;[|split;[exact frontA|lia]].
 intros fr lo hi Nf Lo Hi. destruct Mm as [->|(-> & Pos)].
 - exact (proj2 (lin3xs6_z_v15_root.root_guard_any k fr lo hi K First Big markA Nf Lo Hi)).
 - exact (proj2 (lin3xs6_z_w48_c_z01_wide.first_guard2 k fr lo hi K First Big markA Pos Nf Lo Hi)).
Qed.
Theorem root_void U2 f2 w2 mm : secondIs k U2 f2 w2 -> rootEmpty k C -> mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q)) -> rootIs w2 mm (S C) (S (mk2 C)) (emptySlot k).
Proof.
 intros W Em Mm. assert (K:7<=k) by lia. destruct (lin3v15_empty.empty_layers k K markA Em) as (Cq & _).
 assert (Hh:S (mk2 C)<=S C/2+1).
 { destruct Em as [Ev _]. unfold markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.div_mod_eq (S C) 2). pose proof (Nat.div_mod_eq (C+1) 2).
   pose proof (Nat.mod_upper_bound (S C) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 split;[right;right;exact Em|]. split;[lia|]. split;[exact Cq|]. split;[exact Hh|].
 split;[exact (proj2 (second_rear _ _ _ W) Em)|]. split;[|split;[exact (frontB Em)|apply grow_step;destruct Mm as [->|(-> & _)];lia]].
 intros fr lo hi Nf Lo Hi. destruct Mm as [->|(-> & Pos)].
 - exact (proj1 (proj2 (proj2 (lin3xs6_z_v15_empty.empty_guard k fr lo hi K Em Big markA Nf Lo Hi)))).
 - exact (proj1 (proj2 (proj2 (lin3xs6_z_x01_empty.empty_guard2 k fr lo hi K Em Big Pos Nf Lo Hi)))).
Qed.
Theorem wide_side : lin3i45_band.wideFour k q -> rootFirst k C \/ rootEmpty k C -> lin3v16_mfour.wideSideF n.
Proof.
 intros W Rt. assert (K:7<=k) by lia. pose proof (lin3w13_rootg.zero_wide k K P64 W) as Pos.
 destruct Rt as [First|Em];[|exact (lin3x01_last.wide_side n z Kz W Em Pos)].
 destruct (lin3x01_last.wide_turns n z Kz) as [U _].
 pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as F5. change (4^5) with 1024 in F5.
 unfold lin3v16_mfour.wideSideF. cbv zeta. split;[exact W|]. split;[exact (lin3w01_gen.trail_count n z Kz)|].
 split;[exact (lin3w01_seed.first_rows k K First (lin3w01_gen.root_before n z Kz))|].
 split;[lia|]. split;[exact Pos|exact (lin3w01_gen.marker_ceiling n z Kz)].
Qed.
Theorem wide_read : k mod 4=3 -> lin3i45_band.wideFour k q -> rootFirst k C \/ rootEmpty k C ->
 exists M fr qe h,readIs M fr qe (S (S q)) /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros K4 W Rt. assert (K:7<=k) by lia. assert (N4:4<=n) by (unfold level in Kz;lia).
 exists (lin3e395_band.initial_width (S n) (Fb1R (S n))),(lin3v16_mfour.frWF n),(lin3v16_mfour.qeWF n),(18+4*q+4). split.
 { right. split;[reflexivity|]. intros U c Site. exact (lin3xs6_z_v16_mfour.wide_last_fold n U c K4 K (wide_side W Rt) Site). }
 assert (Eu:lin3v16_mfour.uWide n=lin3e705_end.turnsLeft (S n) (18+4*q+4)).
 { unfold lin3v16_mfour.uWide,lin3e705_gate.tailPairs. f_equal. lia. }
 assert (Eq:lin3v16_mfour.qeWF n=PK k+4+lin3v16_mfour.uWide n*(PK k+3)+lin3e705_gate.tailWait q) by reflexivity.
 pose proof (lin3v16_mfour.turns_wide n) as (T1 & T2).
 unfold lin3ex4_pass.sizeP. cbv zeta. rewrite <-Eu,Eq. unfold lin3e705_gate.tailWait.
 split;[unfold lin3v16_mfour.frWF,lin3i39_rows.entryFront;destruct (Nat.even _);discriminate|]. split;[lia|].
 split;[generalize (lin3v16_mfour.uWide n*(PK k+3));intros;lia|]. split;[exact (conj T1 T2)|].
 split;[generalize (lin3v16_mfour.uWide n*(PK k+3));intros;lia|exact (lin3v16_mfour.cap_fold n0 z Kz K4)].
Qed.
End Any.
