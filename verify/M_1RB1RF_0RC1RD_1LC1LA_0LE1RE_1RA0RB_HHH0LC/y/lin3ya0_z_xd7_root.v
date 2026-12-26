(* lin3ya0_z_xd7_root: lin3xd7_root, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e720_land lin3e786_test lin3e83_law lin3ex4_pass lin3xs6_z_ex4_pass lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i08_join lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3i48_level lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3r_rules lin3v05_end lin3v08_fold lin3xs6_z_v08_fold lin3v10_fold lin3v10_gen lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v15_empty lin3xs6_z_v15_empty lin3v15_faceg lin3xs6_z_v15_faceg lin3v15_last lin3xs6_z_v15_last lin3v18_facew lin3xs6_z_v18_facew lin3w03_size lin3xs6_z_w03_size lin3w11_size lin3xs6_z_w11_size lin3w12_guards lin3xs6_z_w12_guards lin3w22_mid lin3w23_marker lin3w35_face lin3xs6_z_w35_face lin3w43_face lin3xs6_z_w43_face lin3w43_step lin3xs6_z_w43_step lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w13_fold lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3ya0_z_w48_c_w16_fold lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w18_low lin3ya0_z_w48_c_w18_low lin3w48_c_w18_pinch lin3ya0_z_w48_c_w18_pinch lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3w48_c_w29_pinch lin3ya0_z_w48_c_w29_pinch lin3w48_c_w35_fold lin3ya0_z_w48_c_w35_fold lin3w48_c_w43_level lin3ya0_z_w48_c_w43_level lin3w54_face lin3xs6_z_w54_face lin3w54_wlevel lin3ya0_z_w54_wlevel lin3x05_case lin3x05_cross lin3xs6_z_x05_cross lin3x05_shape lin3x47_root lin3xs6_z_x47_root lin3x47_step lin3xs6_z_x47_step lin3ex4_root lin3ya0_z_ex4_root lin3xd7_spent lin3ya0_z_xd7_spent lin3v18_second lin3e786_switch lin3i49_rows lin3f10_guard lin3xs6_z_f10_guard lin3w12_rowg lin3xs6_z_w12_rowg.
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
From L3 Require Import lin3xd7_root.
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
Definition lowRow k (U2:Z) (f2:lin3f27_link.front) : Prop :=
 Z.of_nat (lin3e653_start.horizonX k)=U2 /\ lin3e786_switch.secondToll k=false /\ lin3e786_test.secondOK k=true /\ lin3v18_second.lowOK k /\
 lin3e653_start.horizonX k<finalK k /\ (forall fr,lin3xs6_z_w12_guards.freeAt 10 (lin3v18_second.secondLow k) (fr,3) (f2,3)).
Theorem low_odd k X F U2 : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> lin3ya0_z_w48_c_w18_low.oddT k X F U2=true ->
 lowRow k U2 (lin3w48_c_w18_low.lowFront (slotOf U2)).
Proof.
 intros K EX EF T. destruct (lin3ya0_z_w48_c_w18_low.odd_facts k X F U2 K EX EF T) as (E2 & Tl & S2 & _ & Ok & J & _).
 refine (conj E2 (conj Tl (conj S2 (conj Ok (conj J _))))). intro fr.
 exact (lin3ya0_z_w48_c_w18_low.odd_free k X F U2 10 fr K EX EF T ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)).
Qed.
Theorem low_even2 k X F U2 : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> lin3ya0_z_w54_wlevel.evenRowT k 0 U2 (F+1) X=true -> lowRow k U2 F1.
Proof.
 intros K EX EF T. destruct (lin3ya0_z_xd7_spent.even_facts2 k X F U2 K EX EF T) as (E2 & Sp & Tl & S2).
 refine (conj E2 (conj Tl (conj S2 (conj _ (conj (proj1 (proj2 Sp)) _))))).
 - intro Od. pose proof (lin3xd7_spent.mod42 _ (proj1 Sp)) as Ev. rewrite Ev in Od. discriminate Od.
 - intro fr. exact (lin3ya0_z_xd7_spent.spent_free2 k K Sp 10 fr ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)).
Qed.
Theorem rows_low2 k z X U2 U3 U4 us f2 fr : 7<=k -> k=z+7 -> pK k=X -> lowRow k U2 f2 -> restT k z X U2 U3 U4 us=true ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upperP k)) (fr,3) (lin3v18_facew.rowsW k z (lin3v18_second.secondLow k))
  ((f2,3)::(lin3w12_rowg.frontOf (slotOf U3),3)::(fronts U4 us 0,3)::lin3w12_guards.aboveF (fun i=>(fronts U4 us i,3)) z).
Proof.
 intros K Kz EX (E2 & _ & _ & _ & _ & Fre) T. pose proof (Fre fr) as A.
 destruct (lin3ya0_z_w48_c_w17_rest.row3 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & _ & _ & B).
 destruct (lin3ya0_z_w48_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & _ & C).
 specialize (B f2). specialize (C (lin3w12_rowg.frontOf (slotOf U3))).
 pose proof (lin3xs6_z_w12_guards.above_all k (fun i=>(fronts U4 us i,3)) z 13
   (fun i Hi=>proj2 (proj2 (lin3ya0_z_w48_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX E2 T i Hi)))) as Ab.
 pose proof (lin3i48_shape.scale_top k 0) as S0. cbn [Nat.add lin3f27_fold.liftP] in S0. rewrite <-S0 in Ab.
 pose proof (lin3i49_rows.dp4 k (k-7) ltac:(clear - K;lia)) as E4.
 unfold lin3v18_facew.rowsW,lin3v18_second.secondLow,lin3i48_shape.thirdRow,lin3i48_shape.fourthRow,lin3xs6_z_w12_guards.freeAt in *. cbv zeta in *.
 destruct A as (A1 & A2). destruct B as (B1 & B2). destruct C as (C1 & C2).
 cbn [lin3xs6_z_w03_size.rowsAll2].
 split;[reflexivity|]. split;[exact A1|]. split;[exact A2|].
 split;[reflexivity|]. split;[exact B1|]. split;[exact B2|].
 split;[exact E4|]. split;[rewrite <-E4;exact C1|]. split;[exact C2|exact Ab].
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
Local Notation stepG := (exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst).
Variable f2:lin3f27_link.front.
Hypothesis Lw : lowRow k U2 f2.
Hypothesis Rs : restT k z X U2 U3 U4 us=true.
Lemma K7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem first_low : lin3e695_law.rootFirst k C -> C<=q -> stepG.
Proof.
 intros First Cq. destruct (lin3ya0_z_ex4_root.frontC n0 z Kz Big) as (f & Fr). destruct Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof Lw as (E2 & Toll & S2 & Ok & Xm & _).
 pose proof (rows_low2 k z X U2 U3 U4 us f2 f K7 Kz EX Lw Rs) as Rows. rewrite <-Fr in Rows.
 refine (lin3xs6_z_v18_facew.low_first_step n0 z M fr qe _ src _ _ _ _ Kz Z1 Zb (proj1 LP) (conj First (conj Cq (conj Toll Ok))) Xm
  (lin3ya0_z_ex4_root.rest_entry n0 z X U2 U3 U4 us Kz EX E2 Rs S2 (or_introl First)) (lin3ya0_z_ex4_root.rest_shape n0 z X U2 U3 U4 us Kz EX E2 Rs)
  (lin3ya0_z_w48_c_w18_pinch.guards_low n z fr qe _ Kz First Big (lin3ya0_z_ex4_root.markQ n0 z Kz P64) Nf Xm (lin3ya0_z_ex4_root.sizeG n0 z M fr qe h Kz Sz) Rows _) V1 V2 Q1 Q2 Cap Start Nx).
 rewrite Fr. rewrite !lin3i48_level.last_cons.
 pose proof (lin3w12_guards.aboveF_last (fun i=>(fronts U4 us i,3)) z) as La. cbv beta in La.
 exact (eq_trans (f_equal fst La) Fl).
Qed.
Theorem void_low : lin3e670_initial.rootEmpty k C -> stepG.
Proof.
 intros Em. pose proof (lin3ya0_z_ex4_root.markQ n0 z Kz P64) as Mq.
 destruct (lin3ya0_z_ex4_root.void_front n0 z Kz Big Em) as (f & Fr). pose proof Sz as (Nf & _ & _ & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof Lw as (E2 & Toll & S2' & Ok & Xm & _).
 destruct (lin3v15_empty.empty_layers k K7 Mq Em) as (Cq & _).
 pose proof (lin3w48_c_w29_pinch.grow_next (lowD k 3) (lin3e504_hist.due k 0) C q Cq) as Gn. pose proof (lin3v18_facew.low_grow k z Xm) as Lg.
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf. pose proof (proj2 (lin3ya0_z_ex4_root.edF n0)) as Ed. pose proof (lin3ya0_z_ex4_root.lim_mono n0) as LM.
 destruct (lin3ya0_z_ex4_root.sizeG n0 z M fr qe h Kz Sz) as (S1 & S2 & _).
 pose proof (rows_low2 k z X U2 U3 U4 us f2 f K7 Kz EX Lw Rs) as Rows.
 refine (lin3xs6_z_v18_facew.low_empty_band_step n0 z M fr qe _ src (qe-(2*(3+z)+1)) qe _ _ Kz Z1 Zb (proj1 LP) (conj Em (conj (Nat.lt_le_incl _ _ Cq) (conj Toll Ok))) Xm
  (lin3ya0_z_ex4_root.rest_entry n0 z X U2 U3 U4 us Kz EX E2 Rs S2' (or_intror (or_intror Em))) (lin3ya0_z_ex4_root.rest_shape n0 z X U2 U3 U4 us Kz EX E2 Rs)
  (lin3xs6_z_v18_facew.guards_empty_low n z fr qe _ _ _ _ K7 Em Big Mq Nf _ _ _) V1 V2 Q1 Q2 Cap Start Nx).
 - rewrite Ed. clear - S1 Rf. lia.
 - rewrite Ed. clear - S2 Lu Gn. lia.
 - rewrite Fr. unfold lin3xs6_z_v18_facew.rowsGL. cbv zeta. split;[|split;[apply le_n|split;[clear - S1;lia|]]].
   + apply (lin3xs6_z_w03_size.all_okL2 _ _ _ _ _ _ _ Rows).
     * rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
     * clear - S2 Lu LM Lg Gn. lia.
   + rewrite !lin3i48_level.last_cons. pose proof (lin3w12_guards.aboveF_last (fun i=>(fronts U4 us i,3)) z) as La. cbv beta in La. exact (eq_trans (f_equal fst La) Fl).
Qed.
End Root.
End WidthS.
