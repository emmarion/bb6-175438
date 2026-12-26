(* lin3ya8_z_xu0_arr: lin3xu0_arr over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e729_caller lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail.
From L3 Require lin3xu0_row lin3xu0_walk lin3xu0_arrive lin3xs4_parts lin3ya3_z_xs4_parts lin3xs4_roots lin3xi2_visit lin3e786_test lin3e653_find.
From L3 Require lin3ya8_z_xu0_cap lin3xs4_tails lin3w48_fast.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e259_index lin3e437_six lin3e554_source lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e716_iter lin3e756_wide lin3e766_view lin3e786_switch lin3f27_fold lin3f27_link lin3f34_rows lin3i22_rear lin3i42_link lin3i48_shape lin3i49_final lin3v05_end lin3xs6_z_v15_faceg lin3v18_second lin3xi2_seed lin3xi2_spent lin3xi2_visit lin3xs4_parts lin3ya3_z_xs4_parts lin3ya3_z_xs4_product lin3xs4_roots.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
From L3 Require Import lin3e670_initial lin3e695_law.
From L3 Require Import lin3e699_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
From L3 Require Import lin3xu0_state lin3ya8_z_xu0_state.
From L3 Require Import lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3ya0_width lin3xi2_seed lin3i22_rear lin3v05_end.
From L3 Require Import lin3xu0_arr.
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
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3xs6_z_v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation quiet := lin3xu0_arrive.quiet.
Local Notation valueAt := lin3e573_order.valueAt.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt.
Local Open Scope nat_scope.
Definition arrT (X:Z) (e3:lin3w48_fast.ent) (rows:list (Z*rstate)) : bool := match rows with
 | (_,s2)::(U3,s3)::us => List.forallb (fun p=>quiet (snd p)) us &&&
   match s2,s3 with
   | Tie,_ => false | Carry,_ => okPaid s3
   | _,Carry => lin3ya8_z_xu0_cap.cap4E e3 U3 (U3/2)%Z X &&& match us with (_,s4)::_ => okPaid s4 | nil => false end
   | _,_ => true end
 | _ => false end.
Section Arr.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Local Notation EntryOK := lin3ya3_z_xs4_product.EntryOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation x := (horizonX k).
Local Notation d2 := (lin3e437_six.secondD k).
Local Notation r2 := (lin3e554_source.initialUpper k).
Local Transparent lin3e786_switch.secondToll.
Local Opaque lin3e786_switch.secondToll.
Theorem tail_quiet U3 s3 us : length us=S z -> s3<>Carry -> List.forallb (fun p=>quiet (snd p)) us=true -> Facts k 1 ((U3,s3)::us) -> TailLaw n0 z (rowsV k 1 false ((U3,s3)::us)).
Proof. intros Ln N Q F. destruct (lin3xu0_arrive.arr_tail k z U3 s3 us k7 Ln N Q F) as (E & O). rewrite E. exact (lin3xs4_tails.tail_law n0 z Kz O). Qed.
Theorem entry_bare U2 U3 us : length us=S z -> List.forallb (fun p=>quiet (snd p)) us=true -> Facts k 0 ((U2,Carry)::(U3,Paid)::us) ->
 forall src:Q*tape,c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src ->
 exists c X,src -[tm]->+ c /\ lin3ya3_z_xs4_product.topOK n0 z X /\ lin3xi2_seed.atRootB (S n0) (rowsRuns (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) X) c.
Proof.
 intros Ln Q F src Start Nx. pose proof k7 as K. cbn [Facts] in F. destruct F as (F2 & _ & _ & F).
 pose proof (tail_quiet U3 Paid us Ln ltac:(discriminate) Q F) as Tl. destruct F as ((Yh & Pd) & _).
 destruct (lin3ya3_z_xs4_parts.to_two n0 z Kz Z1 Zb _ Tl src Nx) as (mid & X0 & R1 & Top & Bt).
 cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & M4 & C5 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. destruct O as (Ev & _ & X12 & _ & Toll & _). change (rU k 0) with x in M4.
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 change (horizonY k<thirdLength x) in Yh.
 assert (Ce:forall m,lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) m) by (intro m;right;rewrite (lin3i49_final.third_base k K);exact Pd).
 set (A:=rowsRuns (rowsV k 2 false us) X0).
 assert (Row:forall b,rowsRuns (rowV k 1 b Paid::rowsV k 2 false us) X0=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (if b then S (thirdLength x) else thirdLength x) A).
 { intro b. rewrite (lin3i48_shape.retry_row _ _ _ _ A (Ce _)),(lin3i49_final.third_base k K). destruct b;reflexivity. }
 change (rowsV k 1 false ((U3,Paid)::us)) with (rowV k 1 false Paid::rowsV k 2 false us) in Bt. rewrite (Row false) in Bt.
 assert (X3:(3<=4^Z.of_nat (dP d2))%Z) by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP d2))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia).
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 X12) ltac:(change (2*rowPrice d2 r2 x<=11*4^Z.of_nat (dP d2))%Z in C5;clear - C5 X3;lia) Tp Toll Yh Bt) as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) X0).
 { change (rowsV k 0 false ((U2,Carry)::(U3,Paid)::us)) with (rowV k 0 false Carry::(rowV k 1 true Paid::rowsV k 2 false us)).
   change (rowV k 0 false Carry::(rowV k 1 true Paid::rowsV k 2 false us)) with ([rowV k 0 false Carry]++(rowV k 1 true Paid::rowsV k 2 false us)).
   rewrite lin3f34_rows.rowsRuns_app,(Row true). unfold lin3xi2_visit.extraTwo. cbv zeta.
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ M4)). reflexivity. }
 rewrite Ex in Ar,Re.
 exists m1,X0. split;[exact (progress_trans _ _ _ _ R1 Run1)|]. split;[exact Top|exact (conj Ar (conj Re Logic.I))].
Qed.
End Arr.
End WidthS.
