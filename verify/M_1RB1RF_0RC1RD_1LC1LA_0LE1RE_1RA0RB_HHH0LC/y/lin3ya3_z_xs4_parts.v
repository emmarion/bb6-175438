(* lin3ya3_z_xs4_parts: lin3xs4_parts over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e573_order lin3e594_prefix lin3e669_align lin3e678_scale lin3e696_room lin3e712_rest lin3e716_seed lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail.
From L3 Require lin3e259_index lin3e504_hist lin3e584_row lin3e668_law lin3e671_law lin3e690_price lin3e714_train lin3e716_iter lin3e720_land lin3e729_inner lin3e756_wide lin3e769_width lin3e785_join lin3e786_fields lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3f29_tail lin3f49_tail lin3i14_e756_wide lin3i14_e785_join lin3i14_f29_tail lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i48_shape lin3i49_form lin3v05_end lin3xs6_z_v11_rear lin3v14_face lin3xs6_z_v14_face lin3xs6_z_v15_faceg lin3v18_second lin3x05_pass lin3xs6_z_xb7_link lin3xe2_rows lin3xs6_z_xi2_link lin3xs4_product lin3ya3_z_xs4_product lin3xs4_stop lin3ya3_z_xs4_stop.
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
From L3 Require Import lin3xs4_parts.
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
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation botG := lin3i42_link.botG.
Local Notation linkOK := lin3xs6_z_xb7_link.linkOK.
Local Notation atRoot := lin3e786_fields.atRoot.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rootD := lin3xs4_product.rootD.
Local Notation mkRoot := lin3xs4_product.mkRoot.
Local Notation rF := lin3xs4_product.rF.
Local Notation rearOf := lin3ya3_z_xs4_product.rearOf.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation EntryOK := lin3ya3_z_xs4_product.EntryOK.
Local Notation RowsOK := lin3ya3_z_xs4_product.RowsOK.
Local Notation topOK := lin3ya3_z_xs4_product.topOK.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation secondRow := lin3i48_shape.secondRow.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation slots := lin3e720_land.slots.
Section Parts.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Local Notation oldTail := (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z).
Definition Vis (mm:nat) : Prop := mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q)).
Definition RootLaw (Cr:nat) (R:rootD) : Prop := forall U c,atRoot n U c -> exists dst,c -[tm]->+ dst /\ siteR n (rearOf n0 R (secondOut k Cr U)) dst.
Definition SecondLaw (Cr:nat) (w2:rowD) : Prop := lin3e786_test.secondOK k=true /\ forall U,secondOut k Cr U=rowsRuns [w2] U.
Definition SecondOK (f:lin3f27_link.front) (w2:rowD) (f2:lin3f27_link.front) : Prop :=
 16*rowsGrow [w2]<=16*rowsGrow [secondRow k]+T /\
 forall lo hi,Pnx (Pnx P)+39<=lo -> hi+rowsGrow [w2]+4<=limit (Pnx P) -> linkOK 10%Z (Pnx P) (f,3) (f2,3) lo hi [w2].
Definition TailLaw (tl:list rowD) : Prop := lin3e785_join.entryPrices k z Inner /\
 (forall t u r0 R U,lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r0 k z) R U ->
   exists w,lin3f49_tail.tenFull k z 0 w /\ lin3f29_tail.stableTail t u r0 k z R /\ U=rowsRuns tl (runsZ T w R)) /\
 (forall u r0 R U,lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r0 k z) R U ->
   exists w,lin3f49_tail.tenFull k z 0 w /\ lin3i14_f29_tail.stableTail true u r0 k z R /\ U=rowsRuns tl (runsZ T w R)).
Definition RestOK (f2:lin3f27_link.front) (tl:list rowD) : Prop :=
 length tl=2+z /\ rowsGrow tl<=rowsGrow oldTail /\
 exists b,forall lo hi,Z.to_nat (13+Z.of_nat z-536870912)+(T+39)<=lo -> hi+2*rowsGrow tl+4<=limit (Pnx (Pnx P)) -> linkOK 11%Z (Pnx (Pnx P)) (f2,3) (F1,b) lo hi tl.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Lemma k7 : 7<=k. Proof. clear - Kz. lia. Qed.
Theorem rows_compose f w2 f2 tl : SecondOK f w2 f2 -> RestOK f2 tl -> RowsOK n0 z f (w2::tl).
Proof.
 intros (G2 & L2) (Len & Gt & b & L3).
 assert (Eg:rowsGrow (w2::tl)=rowsGrow [w2]+rowsGrow tl) by (change (w2::tl) with ([w2]++tl);apply lin3xe2_rows.grow_app).
 assert (Eo:rowsGrow (lin3i48_shape.rowsOf k z)=rowsGrow [secondRow k]+rowsGrow oldTail) by (change (lin3i48_shape.rowsOf k z) with ([secondRow k]++oldTail);apply lin3xe2_rows.grow_app).
 split;[cbn [length];rewrite Len;reflexivity|]. rewrite Eg,Eo. split;[clear - G2 Gt;lia|].
 exists b. intros lo hi Lo Hi.
 pose proof (lin3i48_shape.scale_top k z) as St. cbn [Nat.add lin3f27_fold.liftP] in St.
 pose proof (lin3i49_form.lift_le (S (S z)) (Pnx (Pnx P))) as Li. cbn [lin3f27_fold.liftP] in Li. rewrite St in Li.
 pose proof (lin3i49_form.limit_mono (Pnx P) (Pnx (Pnx P)) ltac:(unfold Pnx;clear;lia)) as LM.
 change (w2::tl) with ([w2]++tl).
 refine (lin3xs6_z_xi2_link.link_app [w2] 10%Z (Pnx P) (f,3) (f2,3) (F1,b) lo _ hi tl eq_refl (L2 _ _ _ _) _).
 - clear - Li Lo. lia.
 - clear - Hi. lia.
 - cbn [length lin3f27_fold.liftP]. change (10+Z.of_nat 1)%Z with 11%Z. apply L3;[exact Lo|clear - Hi LM;lia].
Qed.
Lemma top_warm t u r0 w (R:list run) : lin3f49_tail.tenFull k z 0 w -> lin3f29_tail.stableTail t u r0 k z R -> Wk n z t u -> topOK n0 z (runsZ T w R).
Proof.
 intros Full St Bv M q' b e Q Cap Start At. assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 destruct (lin3xs6_z_v14_face.top_any n z q' Kz Zb Q) as (Q1 & Q2 & Uq & Room).
 exact (lin3xs6_z_v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Kz N4 ltac:(clear - Zb;lia)
   Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(clear - N4;lia)) (lin3v14_face.end_any n z q' t u r0 Kz Z1 Q Bv) Cap Start At).
Qed.
Lemma top_ice u r0 w (R:list run) : lin3f49_tail.tenFull k z 0 w -> lin3i14_f29_tail.stableTail true u r0 k z R -> lin3e690_price.affordable k z true u -> topOK n0 z (runsZ T w R).
Proof.
 intros Full St Af M q' b e Q Cap Start At.
 destruct (lin3xs6_z_v14_face.top_any n z q' Kz Zb Q) as (Q1 & Q2 & Uq & Room).
 assert (U1:1<=u) by (unfold lin3e690_price.affordable,lin3e690_price.lowAt in Af;clear - Af;lia).
 destruct (lin3i21_kind.ice_rear_any u r0 k z R U1 Kz St) as (p & Wp & Sf).
 exact (lin3xs6_z_v11_rear.top_next_regularA (13+Z.of_nat z) M n z (S z) (Wk (S n) (S z)) w R q' b e Kz ltac:(clear - Zb;lia)
   Full Q1 Q2 Uq Room (lin3v14_face.end_ice_any n z q' u p R Kz Z1 Q Af Wp Sf) Cap Start At).
Qed.
Theorem to_two tl : TailLaw tl -> forall src:Q*tape,nextAt n0 z false (Wk n z) src ->
 exists mid X,src -[tm]->+ mid /\ topOK n0 z X /\ lin3e729_inner.beforeTwo n (rowsRuns tl X) mid.
Proof.
 intros (EP & I1 & I2) src Nx.
 destruct Nx as [(b & v & T0 & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner) by (unfold lin3e769_width.outputRoute;destruct z as [|z'];[lia|reflexivity]).
   rewrite Zo in W.
   destruct (lin3f49_tail.entry_return_v n b v _ _ z Inner src W EP) as (c & R & U & site & mid & P0 & _ & _ & _ & _ & Data & Move & Bt).
   destruct (I1 _ _ _ _ _ Data) as (w & Full & St & EU). rewrite EU in Bt.
   exists mid,(runsZ T w R). split;[exact (progress_evstep_trans _ _ _ _ P0 Move)|]. split;[exact (top_warm _ _ _ _ _ Full St Bv)|exact Bt].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (lin3i14_f49_tail.entry_return_v n true u _ _ z Inner src W EP') as (c & R & U & site & mid & P0 & _ & _ & _ & _ & Data & Move & Bt).
   destruct (I2 _ _ _ _ Data) as (w & Full & St & EU). rewrite EU in Bt.
   exists mid,(runsZ T w R). split;[exact (progress_evstep_trans _ _ _ _ P0 Move)|]. split;[exact (top_ice _ _ _ _ Full St Af)|exact Bt].
Qed.
Theorem entry_compose R Cr w2 tl : RootLaw Cr R -> SecondLaw Cr w2 -> TailLaw tl -> EntryOK n0 z R (w2::tl).
Proof.
 intros Rl (S2 & Sl) Tl src Start Nx. destruct (to_two tl Tl src Nx) as (mid & X & R1 & Top & Bt).
 destruct (lin3e786_fields.to_root n _ mid k7 (proj1 (lin3e786_test.second_decides k k7) S2) Bt) as (root & R2 & At).
 destruct (Rl _ root At) as (c & R3 & Site). rewrite Sl in Site.
 exists c,X. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 R2) R3)|]. split;[exact Top|exact Site].
Qed.
Theorem parts_level mm R Cr w2 f2 tl :
 StopOK n z mm -> (Vis mm -> RootOK n0 mm R) -> RootLaw Cr R -> SecondLaw Cr w2 -> SecondOK (rF R) w2 f2 -> TailLaw tl -> RestOK f2 tl ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros St Rt Rl Sl So Tl Ro. apply (lin3ya3_z_xs4_product.product_level n0 z mm R (w2::tl) Kz St).
 - apply Rt. destruct St as (M & fr & qe & h & [(-> & _)|(-> & J & _)] & _);[left;reflexivity|right;exact (conj eq_refl J)].
 - exact (entry_compose R Cr w2 tl Rl Sl Tl).
 - exact (rows_compose _ _ _ _ So Ro).
Qed.
End Parts.
