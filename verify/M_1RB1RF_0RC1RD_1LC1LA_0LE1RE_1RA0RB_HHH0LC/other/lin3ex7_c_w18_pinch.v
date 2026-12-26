From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e548_cut lin3e56_memo lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e699_pin lin3e720_land lin3e72_ind lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w17_rest lin3ex7_c_w18_low lin3ex7_pow lin3f10_guard lin3f27_fold lin3f27_link lin3i08_join lin3i09_last lin3i09_slots lin3i18_cap lin3i22_rear lin3i42_link lin3i48_level lin3i48_shape lin3i49_form lin3i49_rows lin3r_rules lin3v04_band lin3v05_end lin3v05_step lin3v08_fold lin3v10_slot lin3v14_face lin3v14_twin lin3v15_last lin3v15_root lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e548_cut lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law lin3e696_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e699_pin.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e699_pin.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e696_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation profile := lin3e584_row.profile.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation gfront := lin3i42_link.gfront.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowsLow k z := (lin3v18_facew.rowsW k z (lin3v18_second.secondLow k)).
Local Open Scope nat_scope.
Lemma root_front k C : 7<=k -> lin3e548_cut.firstOver k C -> 12<=C ->
 exists f,lin3i42_link.botG (FE,3) (lin3e720_land.slots k C)=(f,3).
Proof.
 intros K F L. pose proof (Nat.mod_upper_bound C 4 ltac:(lia)) as B.
 destruct (C mod 4) as [|[|[|[|x]]]] eqn:E;[| | | |exfalso;lia].
 - eexists. exact (proj2 (lin3v15_root.root_slots_zeroG k C K F L E)).
 - eexists. exact (proj2 (lin3v10_slot.root_slots_one k C K F L E)).
 - rewrite (lin3i09_slots.slots_two k C L E). cbv zeta. eexists. reflexivity.
 - eexists. exact (proj2 (lin3v15_root.root_slots_three k C K F L E)).
Qed.
Theorem rows_low k z X F U2 U3 U4 us fr : 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w18_low.oddT k X F U2=true -> lin3ex7_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP k)) (fr,3) (rowsLow k z)
  ((lin3ex7_c_w18_low.lowFront (lin3ex7_c_w12_level.slotOf U2),3)::(lin3w12_rowg.frontOf (lin3ex7_c_w12_level.slotOf U3),3)::(lin3ex7_c_w12_level.fronts U4 us 0,3)::
   lin3w12_guards.aboveF (fun i=>(lin3ex7_c_w12_level.fronts U4 us i,3)) z).
Proof.
 intros K Kz EX EF To T. pose proof (proj1 (lin3ex7_c_w18_low.odd_facts k X F U2 K EX EF To)) as E2.
 pose proof (lin3ex7_c_w18_low.odd_free k X F U2 10 fr K EX EF To ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia)) as A.
 destruct (lin3ex7_c_w17_rest.row3 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & _ & _ & B).
 destruct (lin3ex7_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & _ & C).
 specialize (B (lin3ex7_c_w18_low.lowFront (lin3ex7_c_w12_level.slotOf U2))). specialize (C (lin3w12_rowg.frontOf (lin3ex7_c_w12_level.slotOf U3))).
 pose proof (lin3w12_guards.above_all k (fun i=>(lin3ex7_c_w12_level.fronts U4 us i,3)) z 13
   (fun i Hi=>proj2 (proj2 (lin3ex7_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX E2 T i Hi)))) as Ab.
 pose proof (lin3i48_shape.scale_top k 0) as S0. cbn [Nat.add lin3f27_fold.liftP] in S0. rewrite <-S0 in Ab.
 pose proof (lin3i49_rows.dp4 k (k-7) ltac:(clear - K;lia)) as E4.
 unfold lin3v18_facew.rowsW,lin3v18_second.secondLow,lin3i48_shape.thirdRow,lin3i48_shape.fourthRow,freeAt in *. cbv zeta in *.
 destruct A as (A1 & A2). destruct B as (B1 & B2). destruct C as (C1 & C2).
 cbn [lin3w03_size.rowsAll2].
 split;[reflexivity|]. split;[exact A1|]. split;[exact A2|].
 split;[reflexivity|]. split;[exact B1|]. split;[exact B2|].
 split;[exact E4|]. split;[rewrite <-E4;exact C1|]. split;[exact C2|exact Ab].
Qed.
Theorem guards_low n z (fr:lin3f27_link.front) qe fs :
 let k:=level n in let C:=lin3e671_law.rootDate k in let q:=lastTurn k in let T:=dP (profile k (S z)) in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let gr:=lin3f27_link.rowGrow d r C (S q) in let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 let f1:=lin3i42_link.botG (FE,3) (lin3e720_land.slots k C) in
 k=z+7 -> lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<lin3e659_bound.wideMarker d r q -> fr<>lin3f27_link.FV ->
 lin3e653_start.horizonX k<finalK k ->
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP k)) f1 (rowsLow k z) fs -> fst (List.last fs f1)=F1 ->
 lin3v18_facew.guardsFW n z fr qe C (lin3e720_land.slots k C) (S q) (lin3e259_index.markerAt 2 C) (lin3v18_second.secondLow k)
  (qe-(2*(3+z)+1)) qe (qe+gr+gs) fs.
Proof.
 intros k C q T d r gr gs f1 K First Big Lq Nf Xm (S1 & S2 & _) Rows Fl.
 pose proof (lin3w03_size.limit_up k z K) as Lu. fold T in Lu.
 pose proof (lin3w03_size.root_floor k z) as Rf. fold T in Rf.
 pose proof (lin3v18_facew.low_grow k z Xm) as Lg. fold gs in Lg.
 assert (Ed:dP d=upperP k) by exact (lin3i08_join.root_scale k).
 apply (lin3v18_facew.guards_first_low n z fr qe);fold k C q d r.
 - clear - K. lia.
 - exact First.
 - exact Big.
 - exact Lq.
 - exact Nf.
 - rewrite Ed. clear - S1 Rf. lia.
 - rewrite Ed. fold gr. clear - S2 Lu. lia.
 - fold gr f1. unfold lin3v18_facew.rowsGL. cbv zeta. fold k. split;[|split;[|split]].
   + apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ Rows).
     * rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). fold T. clear - S1. lia.
     * pose proof (lin3i49_form.limit_mono (upperP k) (Pnx (upperP k)) ltac:(unfold Pnx;clear;lia)) as LM. clear - S2 Lu LM Lg. lia.
   + clear - Lg. lia.
   + clear - S1. lia.
   + exact Fl.
Qed.
Theorem pinch_step_low n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v04_band.fullBand k q -> (5*measured k q<2^pK k)%Z ->
 lin3e695_law.rootFirst k C -> lin3e696_law.rootCase k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> lin3ex7_c_w18_low.oddT k X F U2=true -> lin3ex7_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Bd Five First Rc Cq Big EX EF To T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3i09_last.two_marker k q K eq_refl Five) as Lq. cbv zeta in Lq.
 destruct (lin3ex7_c_w18_low.odd_facts k X F U2 K EX EF To) as (E2 & Toll & S2 & _ & Ok & Xm & _).
 destruct (root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 assert (N3:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 assert (Odd1:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 assert (Sh:lin3v14_face.shapeF n z).
 { unfold lin3v14_face.shapeF. cbv zeta. fold k.
   destruct (lin3ex7_c_w17_rest.row3 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & E & O3 & _). destruct (lin3ex7_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & O4 & _).
   split;[exact E|]. split;[exact O3|]. split;[exact O4|]. intros i Hi. exact (proj1 (proj2 (lin3ex7_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX E2 T i Hi))). }
 assert (Ew:lin3i48_level.entryW n z).
 { unfold lin3i48_level.entryW. cbv zeta. fold k. split;[exact (lin3ex7_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX E2 T)|]. split;[exact S2|exact Rc]. }
 pose proof (rows_low k z X F U2 U3 U4 us f K Kz EX EF To T) as Rows. rewrite <-Fr in Rows.
 assert (Gd:=guards_low n z (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n) _ Kz First Big Lq
   ltac:(unfold lin3v14_twin.frMP;destruct (Nat.even (lin3v08_fold.uT n));discriminate) Xm (lin3w11_size.pinch_sizes n z Kz) Rows).
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold k,level in Kz;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 refine (lin3v18_facew.low_first_step n0 z _ _ _ (lin3v08_fold.uT n) src _ _ _ _ Kz Z1 Zb
   (lin3v15_last.last_mergeTwo_pinch n z Kz K4 Bd (lin3w11_size.pinch_room n z Kz) (fun _=>Lq))
   (conj First (conj Cq (conj Toll Ok))) Xm Ew Sh (Gd _) (Nat.le_add_r _ 2) (Nat.le_add_r _ 2) _ _
   (lin3v05_end.cap_step n (S z) N3 Odd1) Start Nx).
 - fold k C. rewrite Fr. rewrite !lin3i48_level.last_cons.
   pose proof (lin3w12_guards.aboveF_last (fun i=>(lin3ex7_c_w12_level.fronts U4 us i,3)) z) as La. cbv beta in La.
   refine (eq_trans (f_equal fst La) _). exact Fl.
 - unfold lin3v14_twin.qeMP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
   subst k q; subst n; revert S1 EP; clear;
   generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S (S n0)))),(lin3v08_fold.uT (S n0)*(PK (level (S n0))+3));
   intros lp vX S1 EP; destruct (Nat.even (lin3v08_fold.uT (S n0))); lia.
 - unfold lin3v14_twin.qeMP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
   subst k q; subst n; revert S1 EP; clear;
   generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S (S n0)))),(lin3v08_fold.uT (S n0)*(PK (level (S n0))+3));
   intros lp vX S1 EP; destruct (Nat.even (lin3v08_fold.uT (S n0))); lia.
Qed.
End WidthS.
