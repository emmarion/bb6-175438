From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e368_origin lin3e395_band lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e701_range lin3e705_end lin3e707_token lin3e712_rest lin3e714_reserve lin3e714_train lin3e715_saved lin3e774_residue lin3e787_site lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_site lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i08_root lin3i22_rear lin3r_rules lin3v04_band lin3v04_pass lin3v04_tail lin3v05_end lin3v06_coarse lin3v08_exit lin3v08_fold lin3v08_full lin3v08_site lin3v08_size lin3v14_face lin3x05_cross lin3x05_face lin3x05_good lin3x05_guard lin3x05_pass lin3x05_site lin3x05_three.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e368_origin lin3e35_kap lin3e700_space lin3e705_end lin3e787_site lin3e91_chain lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation foldW := lin3e395_band.initial_width.
Local Notation Wk := lin3v05_end.Wk.
Local Notation bandT := lin3v08_fold.bandT.
Local Notation uT := lin3v08_fold.uT.
Local Notation frT := lin3v08_fold.frT.
Local Notation qeT := lin3v08_fold.qeT.
Local Notation k1_gaps := lin3v08_fold.k1_gaps.
Ltac sizeOf At k :=
 match type of At with lin3i03_meter.metAt _ _ (lin3e714_reserve.margin _ _ _ _ ?a _) _ _ => k a end.
Theorem occ_merge_base n U c :
 let k:=level n in let q:=lastTurn k in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> chooseStop k q=MergeTwo ->
 (15*lin3e701_range.deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k))%Z ->
 occSite n U c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q (occRear k U) MergeTwo dst.
Proof.
 intros k q j d K Stop Max (_ & Test & Site).
 fold k q in Test,Site. rewrite Stop in Test,Site. cbn [selected] in Site.
 exact (lin3v04_tail.tail_merge_base n q _ c (lin3e700_space.room_to_cross n K) Test Max Site).
Qed.
Theorem occ_short_baseX n U c :
 let k:=level n in let q:=lastTurn k in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> chooseStop k q=MergeTwo ->
 (360*4^Z.of_nat (PK k)<15*lin3e701_range.deficit k (j+2) (2+S d)<=412*4^Z.of_nat (PK k))%Z ->
 occSite n U c ->
 exists dst,c -[tm]->* dst /\ lin3v08_site.shortSiteX n q (occRear k U) dst.
Proof.
 intros k q j d K Stop Band (_ & Test & Site).
 fold k q in Test,Site. rewrite Stop in Test,Site. cbn [selected] in Site.
 exact (lin3v08_site.tail_short_baseX n q _ c (lin3e700_space.room_to_cross n K) Test Band Site).
Qed.
Theorem occ_merge_band n U c :
 let k:=level n in let q:=lastTurn k in
 7<=k -> lin3v04_band.fullBand k q -> occSite n U c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q (occRear k U) MergeTwo dst.
Proof.
 intros k q K B Site.
 exact (occ_merge_base n U c K (lin3v04_band.full_stop _ _ B) (lin3v04_band.full_deficit k K B) Site).
Qed.
Theorem occ_short_bandX n U c :
 let k:=level n in let q:=lastTurn k in
 7<=k -> lin3v04_band.shortBand k q -> occSite n U c ->
 exists dst,c -[tm]->* dst /\ lin3v08_site.shortSiteX n q (occRear k U) dst.
Proof.
 intros k q K B Site.
 exact (occ_short_baseX n U c K (lin3v04_band.short_stop _ _ B) (lin3v04_band.short_deficit k K B) Site).
Qed.
Theorem occ_full_pass n U src :
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let u:=turnsLeft m (18+4*q+2) in let b:=Nat.even u in
 k mod 4=3 -> 7<=k -> lin3v04_band.fullBand k q -> occSite n U src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3v04_pass.mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) (occRear k U))) dst.
Proof.
 intros m k q d u b K4 K7 B Site.
 destruct (occ_merge_band n U src K7 B Site) as (mid & R1 & X).
 fold k q in X.
 pose proof Site as (_ & Test & _). fold k q in Test.
 rewrite (lin3v04_band.full_stop _ _ B) in Test.
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (_ & _ & Cnt).
 fold k q in Cnt.
 destruct (lin3v08_full.full_exit n q _ mid K4 K7 eq_refl B Test (lin3e700_space.room_to_cross n K7) Cnt
   (lin3v08_exit.turns_four n K4 K7) X) as (dst & R2 & M).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 R2)|exact M].
Qed.
Theorem occ_short_pass n U src :
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let u:=turnsLeft m (18+4*q+2) in
 k mod 4=3 -> 7<=k -> lin3v04_band.shortBand k q -> occSite n U src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (lin3v08_exit.shortSize k u d) 3)
   (den (trailRuns (previousGaps k q) (occRear k U))) dst.
Proof.
 intros m k q d u K4 K7 B Site.
 assert (U4:4<=u) by exact (lin3v08_exit.turns_four n K4 K7).
 destruct (occ_short_bandX n U src K7 B Site) as (mid & R1 & X).
 fold k q in X.
 pose proof Site as (_ & Test & _). fold k q in Test.
 rewrite (lin3v04_band.short_stop _ _ B) in Test.
 cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & En & Bad).
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (_ & _ & Cnt).
 fold k q in Cnt.
 destruct (lin3v08_exit.short_exit n q _ mid K4 (lin3e700_space.room_to_cross n K7) Cnt En Bad U4 X) as (dst & R2 & M).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 R2)|exact M].
Qed.
Local Transparent upperP.
Theorem occ_two_reading n U (full:bool) (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> bandT k q full -> occSite n U src ->
 qeT n full+j+1<=lin3e714_train.limit (upperP k) ->
 (frT n full=lin3f27_link.FE -> 0<j) ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (foldW m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (frT n full) (qeT n full+j)) (den (occRear k U)) dst.
Proof.
 cbv zeta. intros K4 K7 B Site Lim Pos.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v08_fold.frT,lin3v08_fold.qeT,lin3v08_fold.uT in *. cbv zeta in *.
 destruct full;cbn [lin3v08_fold.bandT andb] in *.
 - pose proof (occ_full_pass n U src) as X. cbv zeta in X.
   destruct (X K4 K7 B Site) as (mid & Run & At). clear X.
   revert At Lim Pos.
   destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));intros At Lim Pos.
   +
     specialize (Pos eq_refl).
     destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
     assert (P0:128<=upperP (S (S n)+2)).
     { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
     change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
     rewrite <-Len in Lim,Pos|-*.
     destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[cbn [length] in Pos;lia|].
     inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
     unfold lin3v04_pass.mergedR in At.
     sizeOf At ltac:(fun a=>pose (S0:=a)).
     assert (Q64:64<=S0) by (unfold S0,PK;lia).
     assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
     assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
     destruct (lin3i08_root.met_turn _ (S n) S0 g gs' _ mid P0 Tg1 Q64 L1 At) as (d1 & R1 & Pa1).
     destruct (lin3i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R2 & Pa2).
     unfold S0 in Pa2.
     exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
     match goal with |- context[lin3h97_link.frontS _ _ _ ?a] =>
       match type of Pa2 with lin3i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
     exact Pa2.
   + unfold lin3v04_pass.mergedR in At.
     sizeOf At ltac:(fun a=>pose (S0:=a)).
     assert (Q64:64<=S0) by (unfold S0,PK;lia).
     destruct (k1_gaps n S0 _ mid K7 Q64 ltac:(unfold S0;lia) At) as (dst & R1 & At1). unfold S0 in At1.
     exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - pose proof (occ_short_pass n U src) as X. cbv zeta in X.
   destruct (X K4 K7 B Site) as (mid & Run & At). clear X.
   assert (Q:64<=lin3v08_exit.shortSize (level n) (turnsLeft (S n) (18+4*lastTurn (level n)+2))
     (3+2*(lastTurn (level n)+2))).
   { unfold lin3v08_exit.shortSize. destruct (Nat.even _);unfold PK;lia. }
   destruct (k1_gaps n _ _ mid K7 Q ltac:(clear - Lim;lia) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Theorem occ_mergeTwo_fold n (full:bool) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> bandT k q full ->
 qeT n full+j+1<=lin3e714_train.limit (upperP k) -> 0<j ->
 lin3x05_pass.lastPassO n (foldW m (Fb1R m)) (frT n full) (qeT n full).
Proof.
 intros m k q j K4 K B Lim J0. unfold lin3x05_pass.lastPassO. cbv zeta. intros U c Site.
 exact (occ_two_reading n U full c K4 K B Site Lim (fun _=>J0)).
Qed.
Theorem occ_merge_fold n0 z (full:bool) (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 bandT k q full -> qeT n full+j+1<=lin3e714_train.limit (upperP k) ->
 lin3x05_cross.occRoot k -> lin3x05_face.entryO n z -> lin3v14_face.shapeF n z ->
 lin3x05_cross.occRows n z (qeT n full) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q j Ek K4 Z1 Zc B Lim Rt Ew Sh Rw Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 pose proof Rt as (_ & _ & _ & Lq & _). fold q in Lq.
 assert (Q:uT n*(PK k+3)+2*q+7<=qeT n full /\ qeT n full<=uT n*(PK k+3)+2*q+16*(PK k+3)+40).
 { unfold lin3v08_fold.qeT,lin3v08_exit.shortSize. cbv zeta. fold k q.
   destruct full;destruct (Nat.even (uT n));split;lia. }
 refine (lin3x05_cross.occ_any_step n0 z _ _ _ (uT n) src lo hi HI fs Ek Z1 Zc
   (occ_mergeTwo_fold n full K4 ltac:(fold k;lia) B Lim Lq)
   _ Rt Ew Sh Rw _ _ (proj1 Q) (proj2 Q) Cap Start Nx); [|fold n;lia|fold n;lia].
 unfold lin3v08_fold.frT. match goal with |- (if ?b then _ else _)<>_ => destruct b end;discriminate.
Qed.
Theorem middle_root k :
 let C:=rootDate k in let x:=lin3x05_guard.contact k in
 7<=k -> C mod 2=1 -> lin3e774_residue.middle (dP (lowD k 3)) x -> lin3x05_three.mergePrice k C.
Proof.
 intros C x K Odd M.
 destruct (lin3x05_three.root_digit k C K (lin3e671_law.root_date k K) Odd) as [D _].
 apply (lin3x05_three.middle_price k C K Odd M).
 exact (lin3x05_good.first_good k x ltac:(lia) D M).
Qed.
