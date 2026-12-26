(* lin3ya8_z_xu0_level: lin3xu0_level over the base of lin3ya0: NO LEVEL CAP, THE NUMBER WIDTH AN ARGUMENT (class lin3ya0_width.Width).  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e729_caller lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail lin3ya0_z_w48_fast.
From L3 Require lin3xu0_row lin3xu0_arrive lin3xs4_parts lin3xs4_rows lin3xs4_roots lin3ya8_z_xt0_tall lin3xt0_rows lin3e653_find.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e259_index lin3e565_tail lin3e570_row lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e716_iter lin3e756_wide lin3e83_law lin3f27_fold lin3f27_link lin3i22_rear lin3i42_link lin3i48_shape lin3i49_form lin3v05_end lin3xs6_z_v15_faceg lin3v18_second lin3xs4_parts lin3ya3_z_xs4_product lin3xs4_roots.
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
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu0_level.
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
Section Level.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma sum_small : 16*(cost k 0 true+cost k 1 true+cost k 2 true)<=T.
Proof.
 destruct (lin3xs4_rows.scale_big n0 z Kz ltac:(clear - Z2;lia)) as (_ & TC). pose proof k7 as K.
 assert (TP:64*Pnx (Pnx (Pnx P))<=T).
 { rewrite <-(lin3i48_shape.scale_top k z). destruct z as [|[|z0]];[lia|lia|]. cbn [Nat.add lin3f27_fold.liftP].
   pose proof (lin3i49_form.lift_le z0 (Pnx (Pnx (Pnx (Pnx (Pnx (Pnx P))))))) as L. unfold Pnx in *. lia. }
 unfold cost. rewrite (lin3xu0_row.row_next_size k 1 K ltac:(lia)),(lin3xu0_row.row_next_size k 0 K ltac:(lia)). change (dP (rD k 0)) with (Pnx P).
 destruct (lin3xu0_row.date_stop k 0 K) as (L0 & _). destruct (lin3xu0_row.date_stop k 1 K) as (L1 & _).
 change (rM k 2) with (thirdLength (rU k 1)). change (rM k 1) with (thirdLength (rU k 0)) in *.
 assert (H0:rM k 0<=C/4+1) by (change (rM k 0) with (S (finalK k));unfold lin3e668_law.finalCall;pose proof (Nat.Div0.div_le_mono (C-12) C 4 ltac:(lia));lia).
 assert (H1:thirdLength (rU k 0)<=rU k 0) by (unfold lin3e565_tail.thirdLength;apply Nat.Div0.div_le_upper_bound;lia).
 assert (H2:thirdLength (rU k 1)<=rU k 1) by (unfold lin3e565_tail.thirdLength;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (Nat.div_mod_eq C 4) as D1. pose proof (lin3xu0_row.row_wide k 0 K ltac:(lia)) as Pb.
 revert TP TC L0 L1 H0 H1 H2 D1 Pb. change (dP (rD k 0)) with (Pnx P). unfold Pnx. generalize T (rM k 0) (rU k 0) (rU k 1) (thirdLength (rU k 0)) (thirdLength (rU k 1)) P C (C/4) (C mod 4). clear. intros. lia.
Qed.
Lemma costs_none us : forall j,List.forallb (fun p=>negb (isCarry (snd p))) us=true -> costs k j false us=0.
Proof. induction us as [|[U st] us IH];intros j Q;[reflexivity|]. cbn [List.forallb snd] in Q. apply andb_prop in Q. destruct Q as (Q0 & Q). cbn [costs cost]. destruct st;try discriminate Q0;exact (IH _ Q). Qed.
Lemma costs_low b us : lowCarry us=true -> costs k 0 b us<=cost k 0 true+cost k 1 true+cost k 2 true.
Proof.
 intro Q. assert (M:forall j c,cost k j c<=cost k j true) by (intros j [|];[apply le_n|apply Nat.le_0_l]).
 destruct us as [|[U0 s0] [|[U1 s1] us]];cbn [costs].
 - lia.
 - pose proof (M 0 b). lia.
 - unfold lowCarry in Q. cbn [List.skipn] in Q. destruct us as [|[U2 s2] us].
   + cbn [costs]. pose proof (M 0 b). pose proof (M 1 (isCarry s0)). lia.
   + cbn [List.forallb snd] in Q. apply andb_prop in Q. destruct Q as (Q0 & Q). cbn [costs]. destruct (isCarry s2);[discriminate Q0|]. rewrite (costs_none us 3 Q).
     pose proof (M 0 b). pose proof (M 1 (isCarry s0)). pose proof (M 2 (isCarry s1)). lia.
Qed.
Local Notation RowsOK := lin3ya3_z_xs4_product.RowsOK.
Local Notation EntryOK := lin3ya3_z_xs4_product.EntryOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Theorem rows_ok (X M:Z) tb b us f : (Z.of_nat k<=Z.of_nat k)%Z -> lin3e83_law.pK k=X -> (forall j,tb j=lin3ya0_z_w48_fast.direct k X j) -> Z.of_nat (rM k 0)=M -> (b=true -> raisedOK k 0) -> (b=true -> f<>FV) ->
 length us=3+z -> lowCarry us=true -> rowsS k X tb 0 b M us=true -> List.last (rowsFr f us) f=F1 -> RowsOK n0 z f (rowsV k 0 b us).
Proof.
 intros Kb EX Tb EM Rs Nf Ln Lc T La. pose proof k7 as K.
 destruct (rows_sound k X tb K Kb EX Tb us 0 b M f ltac:(clear - Ln Kz;lia) EM Rs Nf T) as (Fs & Lk).
 assert (Lv:length (rowsV k 0 b us)=3+z).
 { rewrite <-Ln. clear. generalize 0,b. induction us as [|[U st] us IH];intros j c;[reflexivity|]. cbn [rowsV length]. f_equal. apply IH. }
 split;[exact Lv|]. split.
 - rewrite (old_rows k z K),<-Ln. pose proof (rowsV_grow k us K 0 b Fs) as G. pose proof (costs_low b us Lc) as Co. pose proof sum_small as Sm. lia.
 - exists 3. intros lo hi Lo Hi. change (Pnx P) with (dP (rD k 0)) in Hi|-*. change (10+Z.of_nat 0)%Z with 10%Z in Lk.
   pose proof (lin3ya8_z_xt0_tall.links_ok _ _ _ _ _ lo hi Lk) as Ok. rewrite Lv in Ok. change (dP (rD k 0)) with (Pnx P) in Ok at 1.
   rewrite (lin3i48_shape.scale_top k z) in Ok. specialize (Ok ltac:(clear - Lo;lia) ltac:(clear - Hi;lia)).
   rewrite lin3xt0_rows.last_map,La in Ok. exact Ok.
Qed.
End Level.
End WidthS.
