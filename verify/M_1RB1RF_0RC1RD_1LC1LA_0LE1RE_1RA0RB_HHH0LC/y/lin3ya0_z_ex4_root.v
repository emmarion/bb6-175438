(* lin3ya0_z_ex4_root: lin3ex4_root, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e786_test lin3e83_law lin3ex4_pass lin3xs6_z_ex4_pass lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i08_join lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3i48_level lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3r_rules lin3v05_end lin3v08_fold lin3xs6_z_v08_fold lin3v10_fold lin3v10_gen lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v15_empty lin3xs6_z_v15_empty lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v18_facew lin3xs6_z_v18_facew lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w22_mid lin3w23_marker lin3w35_face lin3xs6_z_w35_face lin3w43_face lin3xs6_z_w43_face lin3w43_step lin3xs6_z_w43_step lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3ya0_z_w48_c_w16_fold lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w18_low lin3ya0_z_w48_c_w18_low lin3w48_c_w18_pinch lin3ya0_z_w48_c_w18_pinch lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3w48_c_w29_pinch lin3ya0_z_w48_c_w29_pinch lin3w48_c_w35_fold lin3ya0_z_w48_c_w35_fold lin3w48_c_w43_level lin3ya0_z_w48_c_w43_level lin3w54_face lin3xs6_z_w54_face lin3w54_wlevel lin3ya0_z_w54_wlevel lin3x05_case lin3x05_cross lin3xs6_z_x05_cross lin3x05_shape lin3x47_root lin3xs6_z_x47_root lin3x47_step lin3xs6_z_x47_step.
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
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3ex4_root.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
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
Local Notation levelT := lin3ya0_z_w48_c_w12_level.levelT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation restT := lin3ya0_z_w48_c_w17_rest.restT.
Local Notation rowFs := lin3w48_c_w13_fold.rowFs.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation F1 := lin3f27_link.F1.
Local Notation uT := lin3v08_fold.uT.
Local Notation rowsE := lin3w54_face.rowsE.
Local Open Scope nat_scope.
Theorem pass_firstE n z M fr qe : let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 lin3v14_cross.rootF n -> lin3xs6_z_v15_faceg.lastPass n M fr qe -> lin3xs6_z_w54_face.stopPassE n z M fr qe (S q) (mk2 C).
Proof.
 intros k q C (First & Cq & Toll & Hx) LP. subst k q C.
 unfold lin3xs6_z_w54_face.stopPassE. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At).
 exists mid. split;[exact Run|]. unfold lin3xs6_z_v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3w54_face.rowsE. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 exact At.
Qed.
Section Root.
Variables (n0 z:nat) (src:Q*tape) (X F U2 U3 U4:Z) (us:list Z) (M:Z) (fr:lin3f27_link.front) (qe h:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
Hypothesis EX : pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis Fl : fronts U4 us z=F1.
Hypothesis LP : lin3xs6_z_ex4_pass.both n M fr qe.
Hypothesis Sz : lin3ex4_pass.sizeP n z M fr qe h.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Nx : nextAt n0 z false (Wk n z) src.
Definition stepG : Prop := exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Lemma K7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma markQ : 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q. Proof. exact (lin3w23_marker.last_marker k K7 P64). Qed.
Lemma sizeG : let T:=dP (profile k (S z)) in let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in
 let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T.
Proof. destruct Sz as (_ & Hh & (W1 & W2) & _). exact (lin3xs6_z_w11_size.stop_sizes n z qe h (S q) Kz Hh (conj (le_n _) (le_S _ _ (le_n _))) W1 W2). Qed.
Lemma frontC : exists f,lin3i42_link.botG (lin3f27_link.FE,3) (lin3e720_land.slots k C)=(f,3).
Proof. exact (lin3w48_c_w18_pinch.root_front k C K7 (lin3e671_law.root_date k K7) ltac:(clear - Big;lia)). Qed.
Lemma edF : lin3e671_law.rootDate k=C /\ dP (lowD k 3)=upperP k. Proof. split;[reflexivity|exact (lin3i08_join.root_scale k)]. Qed.
Lemma lim_mono : lin3e714_train.limit (upperP k)<=lin3e714_train.limit (Pnx (upperP k)).
Proof. exact (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)). Qed.
Lemma rest_shape : Z.of_nat (lin3e653_start.horizonX k)=U2 -> restT k z X U2 U3 U4 us=true -> lin3v14_face.shapeF n z.
Proof.
 intros E2 T. unfold lin3v14_face.shapeF. cbv zeta.
 destruct (lin3ya0_z_w48_c_w17_rest.row3 k z X U2 U3 U4 us K7 Kz EX E2 T) as (_ & E & O3 & _). destruct (lin3ya0_z_w48_c_w17_rest.row4 k z X U2 U3 U4 us K7 Kz EX E2 T) as (_ & O4 & _).
 split;[exact E|]. split;[exact O3|]. split;[exact O4|]. intros i Hi. exact (proj1 (proj2 (lin3ya0_z_w48_c_w17_rest.above_at k z X U2 U3 U4 us K7 Kz EX E2 T i Hi))).
Qed.
Lemma rest_entry : Z.of_nat (lin3e653_start.horizonX k)=U2 -> restT k z X U2 U3 U4 us=true -> lin3e786_test.secondOK k=true -> lin3e696_law.rootCase k C -> lin3i48_level.entryW n z.
Proof. intros E2 T S2 Rc. exact (conj (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K7 Kz EX E2 T) (conj S2 Rc)). Qed.
Theorem first_paid : lin3e695_law.rootFirst k C -> C<=q -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros First Cq T. destruct frontC as (f & Fr). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 refine (lin3xs6_z_v15_last.first_step n0 z M fr qe _ src _ _ _ (rowFs U2 U3 U4 us z) Kz Z1 Zb (proj1 LP) (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K7))))
  (lin3ya0_z_w48_c_w12_level.entry_of n z X F U2 U3 U4 us K7 Kz EX EF T (or_introl First)) (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T)
  (lin3xs6_z_w12_guards.guards_free n z fr qe _ Kz First Big markQ Nf sizeG _ _) V1 V2 Q1 Q2 Cap Start Nx).
 - rewrite Fr. exact (lin3ya0_z_w48_c_w12_level.level_rows k z X F U2 U3 U4 us K7 Kz EX EF T f).
 - rewrite Fr. exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl).
Qed.
Theorem first_tight : lin3e695_law.rootFirst k C -> C<=q -> lin3ya0_z_w48_c_w24_two.paidT k X F U2=true -> restT k z X U2 U3 U4 us=true -> (2*(8*Z.of_nat k+64)<=U2)%Z -> stepG.
Proof.
 intros First Cq Tp Tr B2. destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U2 K7 EX EF Tp) as (E2 & Tl & S2 & _).
 exact (lin3xs6_z_w35_face.tight_first_step n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj1 LP) (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K7))))
  (rest_entry E2 Tr S2 (or_introl First)) (rest_shape E2 Tr)
  (lin3ya0_z_w48_c_w35_fold.guards_tight n z X F U2 U3 U4 us fr qe K7 Kz EX EF Tp Tr B2 Fl First Big markQ Nf sizeG) V1 V2 Q1 Q2 Cap Start Nx).
Qed.
Theorem first_odd2 : lin3e695_law.rootFirst k C -> C<=q -> lin3ya0_z_w48_c_w18_low.oddT k X F U2=true -> restT k z X U2 U3 U4 us=true -> stepG.
Proof.
 intros First Cq To T. destruct frontC as (f & Fr). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w18_low.odd_facts k X F U2 K7 EX EF To) as (E2 & Toll & S2 & _ & Ok & Xm & _).
 pose proof (lin3ya0_z_w48_c_w18_pinch.rows_low k z X F U2 U3 U4 us f K7 Kz EX EF To T) as Rows. rewrite <-Fr in Rows.
 refine (lin3xs6_z_v18_facew.low_first_step n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj1 LP) (conj First (conj Cq (conj Toll Ok))) Xm
  (rest_entry E2 T S2 (or_introl First)) (rest_shape E2 T)
  (lin3ya0_z_w48_c_w18_pinch.guards_low n z fr qe _ Kz First Big markQ Nf Xm sizeG Rows _) V1 V2 Q1 Q2 Cap Start Nx).
 rewrite Fr. rewrite !lin3i48_level.last_cons.
 pose proof (lin3w12_guards.aboveF_last (fun i=>(fronts U4 us i,3)) z) as La. cbv beta in La.
 exact (eq_trans (f_equal fst La) Fl).
Qed.
Theorem first_even3 : lin3e695_law.rootFirst k C -> C<=q -> lin3ya0_z_w54_wlevel.levelE k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros First Cq T. destruct frontC as (f & Fr). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w54_wlevel.row2E k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 destruct (lin3ya0_z_w54_wlevel.row3E k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & S3 & _).
 pose proof (lin3w54_wlevel.grow_le k z K7 S3) as Gl.
 pose proof (lin3ya0_z_w54_wlevel.level_rowsE k z X F U2 U3 U4 us K7 Kz EX EF T f) as Rows. rewrite <-Fr in Rows.
 assert (Gd:=lin3ya0_z_w54_wlevel.guards_freeE n z fr qe _ Kz First Big markQ Nf ltac:(pose proof sizeG as S0;cbv zeta in S0;clear - S0 Gl;lia) Rows (lin3w54_wlevel.last_frontE U2 U4 us z _ Fl)).
 assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 exact (lin3xs6_z_w54_face.face_stepE n0 z M fr qe _ _ src _ _ _ _ Kz N4 Z1 Zb (lin3ya0_z_w54_wlevel.entry_ofE n z X F U2 U3 U4 us K7 Kz EX EF T (or_introl First))
  (lin3ya0_z_w54_wlevel.shape_ofE n z X F U2 U3 U4 us K7 Kz EX EF T)
  (pass_firstE n z M fr qe (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K7)))) (proj1 LP)) Gd
  (lin3ya0_z_w54_wlevel.front_bandE n z fr qe _ _ _ _ _ _ Kz S3 Gd V1 V2 Q1 Q2) Cap Start Nx).
Qed.
Lemma void_front : lin3e670_initial.rootEmpty k C -> exists f,lin3i42_link.botG (lin3f27_link.FE,3) (lin3v15_empty.emptySlot k)=(f,3).
Proof. intro Em. destruct (lin3v15_empty.empty_slots k K7 Em ltac:(clear - Big;lia)) as (_ & [(_ & E)|(_ & E)]);eexists;exact E. Qed.
Theorem void_paid : lin3e670_initial.rootEmpty k C -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros Em T. destruct (void_front Em) as (f & Fr). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 destruct (lin3v15_empty.empty_layers k K7 markQ Em) as (Cq & _).
 pose proof (lin3w48_c_w29_pinch.grow_next (lowD k 3) (lin3e504_hist.due k 0) C q Cq) as Gn.
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (proj2 edF) as Ed. pose proof lim_mono as LM.
 destruct sizeG as (S1 & S2 & _).
 refine (lin3xs6_z_v15_last.empty_step n0 z M fr qe _ src (qe-(2*(3+z)+1)) qe _ (rowFs U2 U3 U4 us z) Kz Z1 Zb (proj1 LP) (conj Em (conj (Nat.lt_le_incl _ _ Cq) (conj Tl (lin3v10_gen.horizon_call k K7))))
  (lin3ya0_z_w48_c_w12_level.entry_of n z X F U2 U3 U4 us K7 Kz EX EF T (or_intror (or_intror Em))) (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T)
  (lin3xs6_z_v15_last.guards_empty n z fr qe _ _ _ _ K7 Em Big markQ Nf _ _ _) V1 V2 Q1 Q2 Cap Start Nx).
 - rewrite Ed. clear - S1 Rf. lia.
 - rewrite Ed. clear - S2 Lu Gn. lia.
 - rewrite Fr. unfold lin3xs6_z_v15_last.rowsG. cbv zeta. split;[|split;[apply le_n|split;[clear - S1;lia|exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl)]]].
   apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ (lin3ya0_z_w48_c_w12_level.level_rows k z X F U2 U3 U4 us K7 Kz EX EF T f)).
   + rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   + clear - S2 Lu LM Gn. lia.
Qed.
Theorem void_odd2 : lin3e670_initial.rootEmpty k C -> lin3ya0_z_w48_c_w18_low.oddT k X F U2=true -> restT k z X U2 U3 U4 us=true -> stepG.
Proof.
 intros Em To T. destruct (void_front Em) as (f & Fr). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w18_low.odd_facts k X F U2 K7 EX EF To) as (E2 & Toll & S2' & _ & Ok & Xm & _).
 destruct (lin3v15_empty.empty_layers k K7 markQ Em) as (Cq & _).
 pose proof (lin3w48_c_w29_pinch.grow_next (lowD k 3) (lin3e504_hist.due k 0) C q Cq) as Gn. pose proof (lin3v18_facew.low_grow k z Xm) as Lg.
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (proj2 edF) as Ed. pose proof lim_mono as LM.
 destruct sizeG as (S1 & S2 & _).
 pose proof (lin3ya0_z_w48_c_w18_pinch.rows_low k z X F U2 U3 U4 us f K7 Kz EX EF To T) as Rows.
 refine (lin3xs6_z_v18_facew.low_empty_band_step n0 z M fr qe _ src (qe-(2*(3+z)+1)) qe _ _ Kz Z1 Zb (proj1 LP) (conj Em (conj (Nat.lt_le_incl _ _ Cq) (conj Toll Ok))) Xm
  (rest_entry E2 T S2' (or_intror (or_intror Em))) (rest_shape E2 T)
  (lin3xs6_z_v18_facew.guards_empty_low n z fr qe _ _ _ _ K7 Em Big markQ Nf _ _ _) V1 V2 Q1 Q2 Cap Start Nx).
 - rewrite Ed. clear - S1 Rf. lia.
 - rewrite Ed. clear - S2 Lu Gn. lia.
 - rewrite Fr. unfold lin3xs6_z_v18_facew.rowsGL. cbv zeta. split;[|split;[apply le_n|split;[clear - S1;lia|]]].
   + apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ Rows).
     * rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
     * clear - S2 Lu LM Lg Gn. lia.
   + rewrite !lin3i48_level.last_cons. pose proof (lin3w12_guards.aboveF_last (fun i=>(fronts U4 us i,3)) z) as La. cbv beta in La. exact (eq_trans (f_equal fst La) Fl).
Qed.
Theorem extra_paid : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros NF Fu T. destruct frontC as (f & Fr). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 destruct (lin3x47_root.full_layers k K7 markQ NF Fu) as (Cq & _).
 destruct (lin3x47_step.grow_full k Cq) as (Ge & Gq).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (proj2 edF) as Ed. pose proof lim_mono as LM.
 destruct sizeG as (S1 & S2 & _).
 refine (lin3xs6_z_x47_step.full_step n0 z M fr qe _ src (qe-(2*(3+z)+1)) qe _ (rowFs U2 U3 U4 us z) Kz Z1 Zb (proj1 LP) (conj NF (conj Fu (conj (Nat.lt_le_incl _ _ Cq) (conj Tl (lin3v10_gen.horizon_call k K7)))))
  (lin3ya0_z_w48_c_w12_level.entry_of n z X F U2 U3 U4 us K7 Kz EX EF T (or_intror (or_introl Fu))) (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T)
  (lin3xs6_z_x47_step.guards_full n z fr qe _ _ _ _ K7 NF Fu Big markQ Nf _ _ _) V1 V2 Q1 Q2 Cap Start Nx).
 - rewrite Ed. clear - S1 Rf. lia.
 - rewrite Ed in Gq|-*. clear - S2 Lu Ge Gq. lia.
 - rewrite Fr. unfold lin3xs6_z_v15_last.rowsG. cbv zeta. split;[|split;[apply le_n|split;[clear - S1;lia|exact (lin3w48_c_w13_fold.last_front U2 U3 U4 us z _ Fl)]]].
   apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ (lin3ya0_z_w48_c_w12_level.level_rows k z X F U2 U3 U4 us K7 Kz EX EF T f)).
   + rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   + clear - S2 Lu LM Ge. lia.
Qed.
Theorem occ_one : C mod 4=1 -> lin3x05_case.lowBand k -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros M1 Band T. destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 destruct (lin3x05_case.case_one k K7 M1 Band) as (Cs & X4).
 assert (Rt:lin3x05_cross.occRoot k) by exact (conj Cs (conj X4 (conj Big (conj markQ Tl)))).
 exact (lin3xs6_z_x05_cross.occ_any_step n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj2 LP) Nf Rt (lin3ya0_z_w48_c_w16_fold.occ_entry n z X F U2 U3 U4 us K7 Kz EX EF T Rt)
  (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T) (lin3ya0_z_w48_c_w43_level.rows_one n z X F U2 U3 U4 us qe h K7 Kz M1 X4 EX EF T Fl Hh W1 W2) V1 V2 Q1 Q2 Cap Start Nx).
Qed.
Theorem occ_three : C mod 4=3 -> lin3x05_case.lowBand k \/ lin3w22_mid.midBand k -> levelT k z X F U2 U3 U4 us=true -> lin3ya0_z_w48_c_w12_level.cutT k 0 U2 (F+2)%Z X=true -> stepG.
Proof.
 intros M3 Band T T2. destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & _).
 assert (Rt:lin3x05_cross.occRoot k).
 { destruct Band as [L|Mi];[exact (lin3x05_shape.occ_root_low n z Kz M3 L Tl markQ)|exact (lin3x05_shape.occ_root_middle n z Kz M3 Mi Tl markQ)]. }
 exact (lin3xs6_z_x05_cross.occ_any_step n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj2 LP) Nf Rt (lin3ya0_z_w48_c_w16_fold.occ_entry n z X F U2 U3 U4 us K7 Kz EX EF T Rt)
  (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T) (lin3ya0_z_w48_c_w16_fold.occ_rowsO n z X F U2 U3 U4 us qe h K7 Kz M3 (proj1 (proj2 Rt)) EX EF T T2 Fl Hh W1 W2) V1 V2 Q1 Q2 Cap Start Nx).
Qed.
Theorem occ_high : C mod 4=1 -> lin3w48_c_w43_level.highBand k -> levelT k z X F U2 U3 U4 us=true -> stepG.
Proof.
 intros M1 Band T. destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Kz EX EF T) as (_ & Tl & Ok & _).
 destruct (lin3w48_c_w43_level.high_facts k K7 M1 Band) as (Pr & XA & X4).
 exact (lin3xs6_z_w43_step.occ_step_any n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj2 LP) Nf (conj (proj1 Pr) (conj XA (conj X4 (conj Big (conj markQ Tl)))))
  (conj (lin3ya0_z_w48_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Kz EX EF T) (conj Ok (lin3w43_face.enter_high n K7 M1 Pr)))
  (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K7 Kz EX EF T) (lin3ya0_z_w48_c_w43_level.rows_one n z X F U2 U3 U4 us qe h K7 Kz M1 X4 EX EF T Fl Hh W1 W2) V1 V2 Q1 Q2 Cap Start Nx).
Qed.
End Root.
End WidthS.
