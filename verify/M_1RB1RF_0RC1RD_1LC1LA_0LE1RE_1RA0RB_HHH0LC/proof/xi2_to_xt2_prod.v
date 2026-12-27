(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e115_to_e362_gate e17_to_f74_low e184_to_e227_upper e185_to_e650_third
 e197_to_e213_contact e202_to_i05_turn e20_to_ex5_tie e224_to_e483_uniform e227_to_e335_child e232_to_e493_land e239_to_e506_start e246_to_h10_exit
 e246_to_h81_walk e252_to_e391_range e259_to_i38_budget e27_to_xv8_fall e289_to_f80_f31_ten e307_to_xi2_seed e318_to_e675_turn e343_to_e695_law
 e395_to_e761_measure e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e437_to_e566_core e445_to_i49_final e448_to_f23_slots
 e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e491_to_e706_join e499_to_e512_hit e547_to_h17_limit e565_to_exv_law e56_to_e57_ev
 e585_to_e684_depth e586_to_e762_edge e629_to_e636_short e630_to_e674_lift e644_to_e648_wide e648_to_x93_return e650_to_xv4_visit e674_to_i47_put
 e678_to_e716_rear e679_to_e695_base e687_to_x04_spent e714_to_x04_gap e72_to_e76_stop e732_to_v12_mid e734_to_i48_rear e734_to_x03_tape
 e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e774_to_xy4_slot2
 e775_to_xu2_fall e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e89_to_e701_range ex4_to_xv5_root f14_to_v07_marg f17_to_h93_rows
 i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face i05_to_w59_pinchs i12_to_w12_guards i24_to_x05_three
 i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn v15_to_x01_empty v16_foldg_to_modes v18_to_w43_level v18_to_xf4_cut v20_to_xm9_room
 v21_cthree_to_cthree w12_to_w14_rootg w22_to_xh1_guard w26_to_xt4_ohead w27_to_xt0_tall w41_to_xt7_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.

Module lin3xi2_step.
(* A regular level step with row two unpaid at 0 mod 4 over a First root, for any stop that reads siteB (lastPassB) *)
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle
 lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation lastRearB := lin3xi2_rear.lastRearB.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma first_rearB k B : let C:=rootDate k in lin3e695_law.rootFirst k C ->
 lastRearB k B=rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (mk2 C) (S (lastTurn k-C)) (lin3e729_slots.slotRuns (upperP k) (lin3e720_land.slots k C) B).
Proof.
 intros C F. unfold lin3xi2_rear.lastRearB,lin3xi2_seed.seedB. cbv zeta. fold C.
 destruct (lin3e787_seed.first_dec k C) as [_|N];[|contradiction].
 unfold lin3xi2_seed.bottomB,lin3e716_fields.originalRear,lin3e729_slots.slotRuns. cbv zeta. fold C.
 destruct (lin3e720_land.slots k C) as [[[a G] x] b]. reflexivity.
Qed.
End lin3xi2_step.

Module lin3xs4_stop.
(* The stop as a part of a regular level, for any rear. siteR is the site with the rear a variable; StopOK is all that a level step needs of a stop: a
   pass at visit count S q (onePass) or S (S q) (twoPass), and its sizes (lin3ex4_pass.sizeP). *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation uT := lin3v08_fold.uT.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.
Local Notation selected := lin3e787_site.selected.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition siteR n (rear:list run) (c:Q*tape) : Prop :=
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\ selected n q rear mode c.
Definition onePass n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear (c:Q*tape),siteR n rear c -> exists mid,c -[tm]->+ mid /\
  lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) mid.
Definition twoPass n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 forall rear (c:Q*tape),siteR n rear c -> exists mid,c -[tm]->+ mid /\
  lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker d r (S q)))
   (den (lin3e716_rear.putRear d r (S q) (wideMarker d r q) rear)) mid.
Definition leaves n (mm:nat) (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 (mm=S q /\ onePass n M fr qe) \/ (mm=S (S q) /\ 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) (S q) /\ twoPass n M fr qe).
Definition StopOK n z (mm:nat) : Prop := exists M fr qe h,leaves n mm M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Theorem site_ordinary n U c : lin3e787_site.siteAt n U c -> siteR n (lin3e787_visit.lastRear (level n) U) c.
Proof. intros (_ & _ & T & S). exact (conj T S). Qed.
Theorem site_occupied n U c : occSite n U c -> siteR n (occRear (level n) U) c.
Proof. intros (_ & T & S). exact (conj T S). Qed.
Theorem site_zero n B c : lin3xi2_site.siteB n B c -> siteR n (lin3xi2_rear.lastRearB (level n) B) c.
Proof. intros (_ & T & S). exact (conj T S). Qed.
(* The passes stated for a particular rear are instances. *)
Import lin3e41_tow lin3e368_origin lin3e787_site lin3e259_index lin3e223_cycle lin3e221_blocks lin3e786_switch lin3e137_cnt.
Theorem occ_merge_base n rear c :
 let k:=level n in let q:=lastTurn k in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 6<=k -> chooseStop k q=MergeTwo ->
 (15*lin3e701_range.deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k))%Z ->
 siteR n rear c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q rear MergeTwo dst.
Proof.
 intros k q j d K Stop Max (Test & Site).
 fold k q in Test,Site. rewrite Stop in Test,Site. cbn [selected] in Site.
 exact (lin3v04_tail.tail_merge_base n q _ c (lin3e700_space.room_to_cross n K) Test Max Site).
Qed.

Theorem occ_merge_band n rear c :
 let k:=level n in let q:=lastTurn k in
 6<=k -> lin3v04_band.fullBand k q -> siteR n rear c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q rear MergeTwo dst.
Proof.
 intros k q K B Site.
 exact (occ_merge_base n rear c K (lin3v04_band.full_stop _ _ B) (lin3v04_band.full_deficit k K B) Site).
Qed.

Theorem occ_full_pass n rear src :
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let u:=turnsLeft m (18+4*q+2) in let b:=Nat.even u in
 k mod 4=3 -> 6<=k -> lin3v04_band.fullBand k q -> siteR n rear src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3v04_pass.mergedR (p4 (upperP k)) b (3*PK k+10+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k q d u b K4 K7 B Site.
 destruct (occ_merge_band n rear src K7 B Site) as (mid & R1 & X).
 fold k q in X.
 pose proof Site as (Test & _). fold k q in Test.
 rewrite (lin3v04_band.full_stop _ _ B) in Test.
 destruct (lin3v06_coarse.coarse_turn6 n (k-6) ltac:(unfold k in *;lia)) as (_ & _ & Cnt).
 fold k q in Cnt.
 destruct (lin3v08_full.full_exit n q _ mid K4 K7 eq_refl B Test (lin3e700_space.room_to_cross n K7) Cnt
   (lin3v08_exit.turns_four n K4 K7) X) as (dst & R2 & M).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 R2)|exact M].
Qed.
Local Notation frT := lin3v08_fold.frT.
Local Notation qeT := lin3v08_fold.qeT.
Local Notation k1_gaps := lin3v08_fold.k1_gaps.
Local Notation foldW := lin3e395_band.initial_width.
Local Transparent upperP.
Ltac sizeOf At k :=
 match type of At with lin3i03_meter.metAt _ _ (lin3e714_reserve.margin _ _ _ _ ?a _) _ _ => k a end.
Theorem occ_two_reading n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 6<=k -> lin3v04_band.fullBand k q -> siteR n rear src ->
 qeT n+j+1<=lin3e714_train.limit (upperP k) ->
 (frT n=lin3f27_link.FE -> 0<j) ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (foldW m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (frT n) (qeT n+j)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 B Site Lim Pos.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v08_fold.frT,lin3v08_fold.qeT,lin3v08_fold.uT in *. cbv zeta in *.
 - pose proof (occ_full_pass n rear src) as X. cbv zeta in X.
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
Qed.

Theorem occ_mergeTwo_fold n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 6<=k -> lin3v04_band.fullBand k q ->
 qeT n+j+1<=lin3e714_train.limit (upperP k) -> 0<j ->
 onePass n (foldW m (Fb1R m)) (frT n) (qeT n).
Proof.
 intros m k q j K4 K B Lim J0. unfold onePass. cbv zeta. intros rear c Site.
 exact (occ_two_reading n rear c K4 K B Site Lim (fun _=>J0)).
Qed.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Opaque upperP.
Theorem site_tailO n rear c :
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 6<=k -> lin3f01_site.tailGuard n q mode -> siteR n rear c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q rear mode dst.
Proof.
 intros k q mode K Guard (Test & Site).
 exact (lin3f01_site.selected_tail n q _ mode c (lin3e700_space.room_to_cross n K) (lin3f01_site.last_room n K) Test Guard Site).
Qed.

Theorem occ_crossTwo_pinch n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 k mod 4=2 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 lin3i08_join.trailOK n ->
 onePass n (lin3i08_pass.startMeter m (Fb1R m)) lin3f27_link.FE (lin3v14_cross.qeCrossP n).
Proof.
 intros m k q K4 K Stop Tg Tr.
 unfold lin3i08_join.trailOK in Tr. cbv zeta in Tr. destruct Tr as (Room & Count & Ar & Gt & En & U4 & Pos & Jc).
 subst m. subst k. subst q.
 unfold onePass. cbv zeta. intros rear c Site.
 pose proof (site_tailO n rear c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3i08_root.met_site_reading n (lastTurn (level n)) _ c1 K4 Room Count Stop Ar Gt En U4 Tgs ltac:(rewrite Len;exact Jc)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz.
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_cross.qeCrossP. cbv zeta.
 rewrite <-Len.
 match goal with |- context[lin3h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.

Theorem occ_crossTwo_fold n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let jj:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d -> ~enables k (j+2) (S d) -> 4<=u ->
 lin3v14_cross.qeCrossF n+jj+2<=lin3e714_train.limit (upperP k) -> (Nat.even u=false -> 0<jj) ->
 onePass n (lin3e395_band.initial_width m (Fb1R m)) lin3f27_link.FE (lin3v14_cross.qeCrossF n).
Proof.
 intros m k q d j u jj K4 K Stop Tg Room Count Ar Gt En Nen U4 Lim Pos.
 unfold lin3v14_cross.qeCrossF in Lim. cbv zeta in Lim.
 subst m jj u d j. subst k. subst q.
 unfold onePass. cbv zeta. intros rear c Site.
 pose proof (site_tailO n rear c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3i16_three.three_site_reading n (lastTurn (level n)) _ c1 K4 Room Count Ar Gt En Nen U4 Tgs
   ltac:(rewrite Len;lia)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz.
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_cross.qeCrossF. cbv zeta.
 rewrite <-Len.
 match goal with |- context[lin3h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.

Theorem site_roomO n rear c :
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 6<=k -> lin3v09_site.roomGuard n q mode -> siteR n rear c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear mode dst.
Proof.
 intros k q mode K Guard (Test & Site).
 exact (lin3v09_site.selected_tail_room n q _ mode c (lin3e700_space.room_to_cross n K)
   (lin3f01_site.last_room n K) Test Guard Site).
Qed.
Local Notation readR := lin3ex4_pass.readR.
Theorem read_one n mode M fr qe : let k:=level n in let q:=lastTurn k in
 6<=k -> lin3e787_stop.chooseStop k q=mode -> lin3v09_site.roomGuard n q mode -> readR n mode M fr qe -> onePass n M fr qe.
Proof.
 intros k q K Stop Rg Rd. unfold onePass. cbv zeta. intros rear c Site.
 pose proof (site_roomO n rear c K) as ST. cbv zeta in ST. fold k q in ST. rewrite Stop in ST.
 destruct (ST Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Local Transparent upperP.
Theorem occ_pinch_band_pass n rear src :
 let m:=S n in let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in
 let u:=turnsLeft m (18+4*q+2) in let b:=negb (Nat.even u) in
 k mod 4=2 -> 6<=k -> lin3v04_band.fullBand k q -> 4<=u -> siteR n rear src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3v04_pass.mergedR (p4 (upperP k)) b (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k q d u b K4 K7 B U4 Site.
 destruct (occ_merge_band n rear src K7 B Site) as (mid & R1 & X).
 fold k q in X.
 pose proof Site as (Test & _). fold k q in Test.
 rewrite (lin3v04_band.full_stop _ _ B) in Test.
 destruct (lin3v06_coarse.coarse_turn6 n (k-6) ltac:(unfold k in *;lia)) as (_ & _ & Cnt).
 fold k q in Cnt.
 destruct (lin3v14_pinchs.pinch_full_exit n q _ mid K4 K7 eq_refl B Test (lin3e700_space.room_to_cross n K7) Cnt U4 X) as (dst & R2 & M).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 R2)|exact M].
Qed.

Theorem occ_pinch_two_reading n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 6<=k -> lin3v04_band.fullBand k q -> 4<=uT n -> siteR n rear src ->
 lin3v14_twin.qeMP n+j+1<=lin3e714_train.limit (upperP k) ->
 (Nat.even (uT n)=false -> 0<j) ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n+j)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 B U4 Site Lim Pos.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v14_twin.frMP,lin3v14_twin.qeMP,lin3v08_fold.uT in *. cbv zeta in *.
 pose proof (occ_pinch_band_pass n rear src) as X. cbv zeta in X.
 destruct (X K4 K7 B U4 Site) as (mid & Run & At). clear X.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 rewrite <-Len in Lim,Pos|-*.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 revert At Lim Pos.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));cbn [negb];intros At Lim Pos.
 - unfold lin3v04_pass.mergedR in At.
   destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
     (or_introl eq_refl) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - specialize (Pos eq_refl).
   destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[cbn [length] in Pos;lia|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
   unfold lin3v04_pass.mergedR in At.
   assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
   destruct (lin3i08_root.met_turn _ (S n) S0 g gs' _ mid P0 Tg1 Q64 L1 At) as (d1 & R1 & Pa1).
   destruct (lin3i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R2 & Pa2).
   unfold S0 in Pa2.
   exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   match goal with |- context[lin3h97_link.frontS _ _ _ ?a] =>
     match type of Pa2 with lin3i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
   exact Pa2.
Qed.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation size_of := lin3ex4_pass.size_of.
Local Notation sweep_le := lin3ex4_pass.sweep_le.
Local Notation cap_pinch := lin3ex4_pass.cap_pinch.
Local Notation cap_fold := lin3ex4_pass.cap_fold.
Local Opaque upperP.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Theorem stop_one n0 z s : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 0<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lin3y03_num.stopP k s ->
 exists M fr qe h,onePass n M fr qe /\ sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 P64 R SP. assert (K:6<=k) by (clear - Kz;lia). assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 pose proof (lin3w24_fold.turns_four3 n z Kz) as U4.
 pose proof (lin3w23_pinch1.one_turns n z Kz) as U1.
 assert (Room:forall M fr qe h,sizeP n z M fr qe h -> qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { intros M fr qe h (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z qe h Kz Hh W1 W2)))). }
 assert (Rg:forall mode,lin3e787_stop.chooseStop k q=mode -> lin3f01_guard.tailArith k q mode -> lin3v09_site.roomGuard n q mode).
 { intros mode St Ar. apply lin3v09_site.guard_room. pose proof (lin3f03_guard.last_four n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite St in Tg. exact (Tg (lin3f03_guard.arith_four k q _ Ar)). }
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 destruct R as [M2|M3].
 - pose proof (cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
   destruct s;cbn [lin3y03_num.stopP] in SP;cbv zeta in SP;fold q in SP.
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mP n) (lin3v16_modes.frOneP n) (lin3v16_modes.qeOneP n) (18+4*q+0)).
     { apply (size_of n z _ _ _ 0 (lin3e456_mar.sweep_size (S n)+PK k+3) 7);[clear;lia|unfold lin3v16_modes.frOneP;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_one n lin3e787_stop.CrossOne _ _ _ K St (Rg _ St Ar)). unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3v16_modes.one_reading_pinch n rear c M2 K St Ar U1 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mP n) lin3f27_link.FE (lin3v14_cross.qeCrossP n) (18+4*q+1)).
     { apply (size_of n z _ _ _ 1 (lin3e456_mar.sweep_size (S n)+2*PK k+6) 7);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v14_cross.qeCrossP;cbv zeta;rewrite ?Nat.add_1_r;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     do 4 eexists. split;[|exact Sz]. pose proof (lin3w20_pinch30.trail_two n z Kz St Ar) as Tr.
     destruct (lin3w16_fold.stop_facts n z Kz St Ar) as (Tg & _).
     exact (occ_crossTwo_pinch n M2 K St Tg Tr).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mP n) (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|unfold lin3v14_twin.frMP;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_one n lin3e787_stop.CrossThree _ _ _ K St (Rg _ St Ar)). unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3v16_cthree.three_reading_pinch n rear c M2 K St Ar U2 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mP n) lin3f27_link.F1 (lin3v16_four.qeFourP n) (18+4*q+3)).
     { apply (size_of n z _ _ _ 3 (lin3e456_mar.sweep_size (S n)+4*PK k+11) 9);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v16_four.qeFourP,lin3v16_four.uFour;cbv zeta;fold k q;try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_one n lin3e787_stop.CrossFour _ _ _ K St (Rg _ St Ar)). unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3v16_four.four_reading_pinch n rear c M2 K St Ar U4 ltac:(clear - Rm;fold k q;lia) Ts).
   + destruct SP as (B & _).
     assert (Sz:sizeP n z (mP n) (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|unfold lin3v14_twin.frMP;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     unfold onePass. cbv zeta. intros rear c Site.
       exact (occ_pinch_two_reading n rear c M2 K B U2 Site ltac:(clear - Rm;fold k q;lia) (fun _=>Lq)).
 - pose proof (cap_fold n0 z M3 N4) as Cap. fold n in Cap.
   destruct s;cbn [lin3y03_num.stopP] in SP;cbv zeta in SP;fold q in SP.
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mF n) (lin3v16_modes.frOneF n) (lin3v16_modes.qeOneF n) (18+4*q+0)).
     { apply (size_of n z _ _ _ 0 (PK k+4) 7);[clear;lia|unfold lin3v16_modes.frOneF;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v16_modes.qeOneF,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_one n lin3e787_stop.CrossOne _ _ _ K St (Rg _ St Ar)). unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3v16_modes.one_reading_fold n rear c M3 K St Ar U1 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mF n) lin3f27_link.FE (lin3v14_cross.qeCrossF n) (18+4*q+1)).
     { apply (size_of n z _ _ _ 1 (2*PK k+7) 7);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra;cbv zeta;rewrite ?Nat.add_1_r;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     destruct (lin3w16_fold.stop_facts n z Kz St Ar) as (Tg & Ro & Cnt & Gt & En & Nen & U4' & _).
     exact (occ_crossTwo_fold n M3 K St Tg Ro Cnt Ar Gt En Nen U4' Rm (fun _=>Lq)).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mF n) (lin3v08_fold.frT n) (lin3v08_fold.qeT n) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|unfold lin3v08_fold.frT;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v08_fold.qeT;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_one n lin3e787_stop.CrossThree _ _ _ K St (Rg _ St Ar)). unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm,Lq|-*.
     exact (lin3v16_cthree.three_reading_fold n rear c M3 K St Ar U2 ltac:(clear - Rm;fold k q;lia) ltac:(intros _ E;fold k q in E;rewrite E in Lq;cbn in Lq;clear - Lq;lia) Ts).
   + destruct SP as (St & Ar). fold q in St,Ar.
     assert (Sz:sizeP n z (mF n) lin3f27_link.F1 (lin3v16_four.qeFourF n) (18+4*q+3)).
     { apply (size_of n z _ _ _ 3 (4*PK k+12) 9);[clear;lia|discriminate| | | | | |exact Cap];
       unfold lin3v16_four.qeFourF,lin3v16_four.uFour;cbv zeta;fold k q;clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     apply (read_one n lin3e787_stop.CrossFour _ _ _ K St (Rg _ St Ar)). unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
     exact (lin3v16_four.four_reading_fold n rear c M3 K St Ar U4 ltac:(clear - Rm;fold k q;lia) Ts).
   + destruct SP as (B & _).
     assert (Sz:sizeP n z (mF n) (lin3v08_fold.frT n) (lin3v08_fold.qeT n) (18+4*q+2)).
     { apply (size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|unfold lin3v08_fold.frT;destruct (Nat.even _);discriminate| | | | | |exact Cap];
       unfold lin3v08_fold.qeT;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
     pose proof (Room _ _ _ _ Sz) as Rm. do 4 eexists. split;[|exact Sz].
     exact (occ_mergeTwo_fold n M3 K B ltac:(clear - Rm;fold k q;lia) Lq).
Qed.
End lin3xs4_stop.

Module lin3xs4_product.
(* the root row: first date, first marker, payment under the row if any, bottom slot, front it ends with *)
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle
 lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation FE := lin3f27_link.FE.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation botG := lin3i42_link.botG.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Record rootD := mkRoot { rU:nat; rH:nat; rPay:option N; rSv:lin3e257_budget.fields; rF:lin3f27_link.front }.
Definition baseOf (P:nat) (R:rootD) (X:list run) : list run := match rPay R with None => lin3e729_slots.slotRuns P (rSv R) X | Some g => lin3x47_face.paidBase P g (rSv R) X end.
(* The root row and then a link, in one step of the meter. *)

(* The band of the top row's size: visit count mm = S q or S (S q), first date C or S C, row growth at most T/16 over the plain rows; dh is the visit count that the growth pays for *)
Theorem band n z qe u0 mm dh v gz q' :
 let k:=level n in let q:=lastTurn k in let T:=dP (profile k (S z)) in let P:=dP (lowD k 3) in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) -> u0<mm -> S q<=mm<=S (S q) -> mm-u0<=dh -> dh+rootDate k<=S (S q) ->
 16*gz<=16*rowsGrow (lin3i48_shape.rowsOf k z)+T ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 qe+(mm-u0)*(P+3)<=q'+2*(3+z)+1 -> q'<=qe+(dh*(P+3)+u0+3*P+12)+gz -> 2*T+1<=q'<=16*T.
Proof.
 intros k q T P K U0 Cm Mm Dh Dq LG V1 V2 QL QH Lo Hi. subst k q T P.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 cbv zeta in R1,R2,R3,Cn,G.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 unfold lin3f27_link.rowGrow in G.
 destruct (lin3v05_band.top_facts (level n) z K) as (HF & HT & L1 & L2 & Hz & _ & _). cbv zeta in HF,HT,L1,L2.
 assert (N:n=z+3) by (unfold level in K;lia).
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 replace (S n+2) with (S (5+z)) in C1,C2 by lia. rewrite Nat.pow_succ_r' in C1,C2.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (TL:2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+43>=cntA (S n) false /\
   2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+41<=cntA (S n) false).
 { unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount.
   revert Cn. generalize (cntA (S n) false),(lastTurn (level n)). intros c q Cn.
   destruct (Nat.even c);
    (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
       pose proof (Nat.mod_upper_bound w 2 ltac:(clear;lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
    intros a b E1 E2;split;(clear - Cm Cn E1 E2 R3;lia). }
 unfold lin3v08_fold.uT in V1,V2.
 set (u:=turnsLeft (S n) (18+4*lastTurn (level n)+2)) in *. clearbody u.
 match type of G with ?a+_+_+_+_+_<=_ => set (sc2:=a) in *;clearbody sc2 end.
 change (dP (lowD (level n) 3)) with (Pnx (PK (level n))) in Lo,G,Hi.
 assert (EY:Pnx (PK (level n))+3+1=4*(PK (level n)+3)) by (unfold Pnx;lia).
 assert (EX:PK (level n)+3=2*P0K (level n)+5) by (unfold PK;(clear;lia)).
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 assert (EN:Pnx (PK (level n))+3=4*PK (level n)+11) by (unfold Pnx;lia).
 pose proof (Nat.mul_le_mono_r _ _ (PK (level n)+3) F5) as FX.
 revert Lo Hi LG G QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm U0 Mm Dh Dq.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros. clear low.
 set (d:=mm-u0) in *.
 assert (D:q+1<=d+u0<=q+2) by (unfold d;(clear - Cm Mm R3;lia)).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*dh)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by (clear;lia). rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v dh X Y F T A2 B2 EY) as P2.
 pose proof (Nat.mul_le_mono_r _ _ Y Dh) as P3.
 clearbody d. revert Lo Hi LG G QL QH P1 P2 P3 FX. generalize (v*X),(d*Y),(dh*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY hY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(clear;lia)) as H2.
 revert G Hi LG H1 H2. generalize (e*Y),(C/2),(C mod 2). intros eY ch cm. intros. unfold Pnx in *. lia.
Qed.
Section Product.
Variables (n0 z:nat).
(* what the rows above the top row must allow: a head standing before the top row at any size in the band goes on to the next level's entry *)
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
Definition topOK (X:list run) : Prop := forall M q' b fl (e:Q*tape),fl<>FV -> 2*T+1<=q'<=16*T -> lin3v14_face.capF n (S z) M -> c0 -[tm]->+ e ->
 lin3i44_tape.atGM M (S n) (13+Z.of_nat z) T (fl,b) q' X e -> exists dst,e -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Definition rearOf (R:rootD) (B:list run) : list run := rearAfter d r (rU R) (rH R) (S (q-rU R)) (baseOf P R B).
Definition RootOK (mm:nat) (R:rootD) : Prop :=
 (C<=rU R<=S C /\ (rPay R<>None -> rU R=S C)) /\ rU R<q /\ rH R<=rU R/2+1 /\ botG (FE,3) (rSv R)=(rF R,3) /\
 match rPay R with None => True | Some g => forall y,y<=limit P -> lin3e717_paid.endBounds P y g end /\
 (forall fr lo hi,fr<>FV -> Pnx P+39<=lo -> hi+rowGrow d r (rU R) mm+3<=limit P -> lin3v13_link.rowGuardV 9%Z d r (rU R) (rH R) mm (rSv R) (fr,3) lo hi).
End Product.
End lin3xs4_product.

Module lin3zf0_top.
Import Individual62 lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_plan lin3e584_row lin3e626_kind lin3b2_rle String lin3e756_step lin3e769_width
 lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
(* The contact row met with front FE: at S q1 it ends exactly as a meeting with front F1 at q1 *)
Import lin3v11_rear.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e699_pin.measured lin3e786_test.secondOK
 lin3e696_law.rootCase lin3e716_rise.rootRear.
Theorem top_fullE k z w :
 let d:=lin3e584_row.profile k (S z) in let P:=dP d in let C:=Pnx P in
 7<=k -> z+7<=k -> lin3f49_tail.tenFull k z w ->
 exists gs yy g u,
  w=(List.app gs [lin3e525_tick.sixGap P],Some yy,Some g)::lin3e572_start.singleton C u /\
  128<=P /\ Datatypes.length gs=5 /\ lin3e737_ramp.smallFee P yy /\ lin3e723_intro.priceB P g /\ lin3e723_intro.residueB P g=3 /\ Forall (lin3h100_zone.between P P) gs /\
  lin3e739_pay.looseBand C (Z.to_N (u-lin3e227_upper.tollL C)).
Proof.
 intros d P C K Z0 (s & p & v & St & Band & Ten & Ex & LP).
 cbv zeta in St,Band.
 destruct (lin3f59_rows.origin_basic k z (PeanoNat.Nat.lt_le_incl _ _ K) Z0) as (A & M & L & R & _).
 destruct (lin3i13_top.top_pin _ _ s p v w R A M L St Band Ten Ex LP) as (Ew & _ & LB).
 pose proof (lin3e735_train.original_prices _ _ 10 A ltac:(lia) (lin3e735_read.marker_room _ R M)
   (proj2 LP 9 ltac:(lia))) as Tg.
 pose proof (lin3f50_ten.ten_window _ _ A M LP) as Pay.
 pose proof (proj1 (proj2 A)) as M4.
 destruct (lin3e734_prices.from_previous _ _ 3 R M4 Pay) as ((FA & FR) & Pb & Rb).
 change (3+4) with 7 in FA,FR,Pb,Rb.
 pose proof (lin3e737_size.small_charge _ _ _ R M4 (Pay 8 ltac:(lia)) (Pay 9 ltac:(lia))) as SC.
 do 4 eexists. split;[exact Ew|]. split;[exact L|]. split;[exact (proj1 Tg)|]. split;[split;[split;[exact (proj1 FA)|exact SC]|exact FR]|]. split;[exact Pb|]. split;[exact Rb|]. split;[|exact LB].
 exact (Forall_impl _ (fun g H=>lin3h100_tail.tagged_between _ g H) (proj2 Tg)).
Qed.
Theorem top_rear_metE (r:Z) M n z w (R:list run) q b (c:Q*tape) :
 let k:=level n in let T:=dP (lin3e584_row.profile k (S z)) in let Cc:=Pnx T in
 7<=k -> z+7<=k -> (1<=r)%Z -> (r+1<=Z.of_nat T)%Z -> lin3e39_sz.ChSz T ->
 lin3f49_tail.tenFull k z w ->
 64<=q -> 2*T<=q -> q+5+3*T+12<=lin3e714_train.limit T -> lin3v11_loose.looseRoomG (r+2) Cc (q+5+3*T+9) ->
 lin3i44_tape.atGM M (S n) r T (lin3f27_link.FE,b) (S q) (runsZ T w R) c ->
 exists dst bb,c -[L3]->* dst /\
  lin3i03_meter.metAt M (S n) (fun s=>lin3e727_six.funding (r+3) false (PEof Cc) (q+5+3*T+9+Cc+3) bb s) (den R) dst.
Proof.
 intros k T Cc K Z0 Rr Rt Ch Full Q Q2 U Room At.
 destruct (top_fullE k z w K Z0 Full) as (gs & yy & g & uu & Ew & L128 & Len & Yb & Pb & Rb & Gs & LB).
 fold T in Ew,L128,Yb,Pb,Rb,Gs,LB. fold Cc in Ew,LB. subst w.
 destruct (lin3zf0_contact.met_top_rearE M (S n) r T gs yy g uu R c (S q) b Rr Rt L128 Ch Gs Yb Pb Rb ltac:(lia)
   ltac:(rewrite Len;unfold lin3e737_ramp.halfP;lia) ltac:(rewrite Len;lia)
   ltac:(rewrite Len;replace (S q+5+3*T+8) with (q+5+3*T+9) by lia;exact Room) LB At) as (dst & Run & Rear).
 cbv zeta in Rear. rewrite Len in Rear. fold Cc in Rear.
 replace (r+2+1)%Z with (r+3)%Z in Rear by lia. replace (S q+5+3*T+8) with (q+5+3*T+9) in Rear by lia.
 exists dst. eexists. exact (conj Run Rear).
Qed.
Theorem top_nextE (r:Z) M n z j i (B:lin3e756_step.sizes) (t:bool) u r0 w (R:list run) q b (c:Q*tape) :
 let k:=level n in let T:=dP (lin3e584_row.profile k (S z)) in let Cc:=Pnx T in
 k=z+7 -> 3<=n -> (1<=r<=r)%Z ->
 lin3f49_tail.tenFull k z w -> lin3f29_tail.stableTail t u r0 k z R ->
 (r+1<=Z.of_nat T)%Z -> lin3e39_sz.ChSz T -> 64<=q -> 2*T<=q -> q+5+3*T+12<=lin3e714_train.limit T -> lin3v11_loose.looseRoomG (r+2) Cc (q+5+3*T+9) ->
 lin3i22_rear.iceExp (S n) j ->
 lin3i22_rear.endArithG n z j i false B t u r0 (PEof Cc) (q+5+3*T+9+Cc+3) ->
 (M<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z -> c0 -[L3]->+ c ->
 lin3i44_tape.atGM M (S n) r T (lin3f27_link.FE,b) (S q) (runsZ T w R) c ->
 exists dst,c -[L3]->+ dst /\ nextAt n i false B dst.
Proof.
 intros k T Cc Ek N4 Rr Full St Rt Ch Q Q2 U Room JE EA Cap Start At.
 destruct (top_rear_metE r M n z w R q b c ltac:(fold k;lia) ltac:(fold k;lia) ltac:(lia) Rt Ch Full Q Q2 U Room At)
   as (mid & bb & Run & Rear).
 destruct (rear_kindA (r+3) n z j i false B t u r0 R _ _ bb M mid ltac:(lia) Ek N4 JE St EA Cap
   (progress_evstep_trans _ _ _ _ Start Run) Rear) as (dst & Run2 & Nx).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Run2)|exact Nx].
Qed.
End lin3zf0_top.

Module lin3xs4_parts.
(* A level step split into its parts: the stop, the root, row two and the rows above.
   RootLaw : what the visit at the root leaves for the stop to read
   SecondLaw Cr w2 : what the visit at root date Cr leaves is the row w2 *)
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle
 lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter.
Local Notation profile := lin3e584_row.profile.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation atRoot := lin3e786_fields.atRoot.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rootD := lin3xs4_product.rootD.
Local Notation rearOf := lin3xs4_product.rearOf.
Local Notation topOK := lin3xs4_product.topOK.
Local Notation rowD := lin3f27_fold.rowD.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Section Parts.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation T := (dP (profile k (S z))).
Definition Vis (mm:nat) : Prop := mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q)).
Definition RootLaw (Cr:nat) (R:rootD) : Prop := forall U c,atRoot n U c -> exists dst,c -[tm]->+ dst /\ siteR n (rearOf n0 R (secondOut k Cr U)) dst.
Definition SecondLaw (Cr:nat) (w2:rowD) : Prop := lin3e786_test.secondOK k=true /\ forall U,secondOut k Cr U=rowsRuns [w2] U.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Lemma contact_big : (13+Z.of_nat z+1<=Z.of_nat T)%Z /\ lin3e39_sz.ChSz T.
Proof.
 split;[pose proof (lin3v05_band.top_facts k z Kz) as (_ & HT & _ & _ & Hz & _);cbv zeta in HT,Hz;lia|].
 rewrite lin3e684_depth.price_at. apply lin3e39_sz.chPL. clear -Kz. lia.
Qed.
(* the two kinds of entry (the lower level's top paid, or bare) are one case of WkI: a bare top at u reads as a paid one at S u (lin3i30_ice.ice_stable_orig) *)
Lemma top_step t u r0 w (R:list run) : lin3f49_tail.tenFull k z w -> lin3f29_tail.stableTail t u r0 k z R -> lin3v17_cstep.WkI n z t u -> topOK n0 z (runsZ T w R).
Proof.
 intros Full St Bv M q0 b fl e Nfl Q Cap Start At. destruct contact_big as (Rt & Ch). destruct fl;[destruct q0 as [|q0];[exfalso;clear -Q;lia|]|assert (Q':2*T<=q0<=16*T) by (clear -Q;lia);clear Q;rename Q' into Q|exfalso;exact (Nfl eq_refl)].
 1:{ set (q':=q0). assert (N4:3<=n) by (clear - Kz Z1;unfold level in Kz;lia). assert (Q0:2*T<=q'<=16*T) by (unfold q';clear -Q;lia).
 destruct (lin3v14_face.top_any n z q' Kz Zb Q0) as (Q1 & Q2 & Uq & Room).
 exact (lin3zf0_top.top_nextE (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Kz N4 ltac:(clear - Zb;lia)
   Full St Rt Ch Q1 (proj1 Q0) Uq Room (lin3v05_end.ice_exp n ltac:(clear - N4;lia)) (lin3v14_face.end_any n z q' t u r0 Kz Z1 Q0 Bv) Cap Start At). }
 rename q0 into q'. assert (N4:3<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 destruct (lin3v14_face.top_any n z q' Kz Zb Q) as (Q1 & Q2 & Uq & Room).
 exact (lin3v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Kz N4 ltac:(clear - Zb;lia)
   Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(clear - N4;lia)) (lin3v14_face.end_any n z q' t u r0 Kz Z1 Q Bv) Cap Start At).
Qed.

End Parts.
End lin3xs4_parts.

Module lin3xt2_site.
(* The root row with the lean rear behind it, from the root date on to the stop site (left_visit, left_shift, left_site). *)
(* the root row from date S C on, C the root date of any parity, once the contact at C has left the rear B behind the marker markerAt 2 C = (C+1)/2:
   at an even date that marker is C/2 = S C/2, at an odd date it is markerAt 2 (S C). The run ends in the stop site lin3xs4_stop.siteR. *)
Import lin3e221_loop lin3e526_path lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e548_cut lin3e504_hist lin3e257_measured
 lin3e671_law lin3e696_return lin3e669_origin lin3e669_align lin3e669_first lin3e669_entry lin3e672_lean lin3e20_zone lin3e525_bridge lin3e259_index
 lin3e573_order lin3v09_root lin3e716_rear lin3e716_turn lin3e716_iter lin3e786_fields lin3x05_slot lin3x05_one lin3e673_left lin3e540_touch
 lin3e700_space lin3e699_guard lin3e699_bound lin3e712_rest lin3e720_second lin3e730_pass lin3e786_switch lin3e787_shift lin3e787_stop lin3e787_site
 lin3e696_rise lin3x05_three lin3e696_room lin3e695_base lin3e699_close.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_site.fourthAge rowPrice lin3e550_first.firstPrice lin3e584_row.profile
 rowFund atDate lin3e502_date.first_date lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP
 afterLean behindLean lin3e675_turn.canTurn lin3e675_zero.fitsRow freeAt lin3h17_e546_gate.rootLimit occBottom rootDate lastTurn lastRoom rearAfter
 lin3e594_prefix.passGaps lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL secondToll lin3e787_pair.pairSite
 beforeShift lin3e720_land.slots.
Local Transparent lin3e668_wrap.extended.
Lemma next_any k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> lin3e548_cut.firstOver k C ->
 forall t,canKeep d r (S C+t) (savedCount d r (S C) (markerAt 2 C) t).
Proof.
 intros d r K F t. destruct (bottom_ready k K) as [V A]. destruct (root_next k C K F) as [W H].
 refine (keep_later d r (S C) (markerAt 2 C) 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia)) _ W H (root_later k C K F) t).
 unfold markerAt. pose proof (Nat.Div0.mul_div_le (C-0+1) 2). pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia.
Qed.
Definition leanRearR k (B:list lin3b2_rle.run) :=
 let C:=S (rootDate k) in
 rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 (rootDate k)) (S (lastTurn k-C)) B.
Definition leftAt n (B:list lin3b2_rle.run) dst :=
 let k:=level n in let C:=S (rootDate k) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 exists R w,onRoot n R C w dst /\ kept d r C (markerAt 2 (rootDate k)) R w B.
Theorem left_visit n B c :
 let k:=level n in let q:=lastTurn k in
 6<=k -> leftAt n B c ->
 exists mid Y pre T post,c -[tm]->* mid /\ onRoot n Y q pre mid /\
  walks (upperP k) (atDate k q) pre Y post T /\ runsZ (upperP k) post T=trailRuns (previousGaps k q) (leanRearR k B).
Proof.
 intros k q K (R & w0 & Start & Old). fold k in Start,Old. set (C:=rootDate k) in *.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (m:=markerAt 2 C) in *.
 pose proof (root_date k K) as F. fold C in F. pose proof (next_any k C K F) as Ready. cbv zeta in Ready. fold d r m in Ready.
 pose proof (room_past k C K F). pose proof (proj1 (turn_spec k K)).
 assert (J:S C<q) by (unfold q;lia). set (t:=q-S C).
 assert (D:S C+t=q) by (unfold t;lia).
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 destruct (run_kept (onRoot n) d r (S C) m R w0 c (B) q t (root_split n)
   (root_walker n K) V Rap L Ready Start Old ltac:(lia)) as (T & w & mid & Path & At & I).
 destruct (Ready t) as (M & Fit & Force & Digit & Land). rewrite D in M,Fit,Force,Digit,Land,At,I.
 destruct (turn_kept _ _ _ _ _ _ _ V Rap L Land I M Fit Force Digit) as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 pose proof (root_split n T q w mid Y pre At Eq) as A.
 change (walks (dP d) (rowIn d r q) pre Y post T1) in Act.
 unfold d,r in Act. rewrite (root_cash k q ltac:(lia)) in Act. change (dP (lowD k 3)) with (upperP k) in Act.
 exists mid,Y,pre,T1,post. split;[exact Path|]. split;[exact A|]. split;[exact Act|].
 change (runsZ (upperP k) post T1=trailRuns (previousGaps k q)
      (putRear d r q (savedCount d r (S C) m t) (rearAfter d r (S C) m t (B)))) in Out.
 unfold leanRearR. fold C q t d r m. cbn [rearAfter]. rewrite D. exact Out.
Qed.
Local Opaque previousGaps.
Local Transparent freeAt atDate.
Theorem left_shift n B c :
 let k:=level n in let q:=lastTurn k in
 6<=k -> leftAt n B c ->
 exists dst,c -[tm]->+ dst /\ beforeShift n q (leanRearR k B) dst.
Proof.
 intros k q K H0. destruct (left_visit n B c K H0) as (c1 & R & z & T & post & Path & H & W & Out).
 fold k q in H,W,Out. unfold onRoot in H.
 pose proof (proj1 (room_to_cross n K)) as L. fold k q in L.
 pose proof H as A. unfold freeAt in A. fold k in A. rewrite (proj2 (Nat.ltb_ge _ _) L) in A.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as Next.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDate in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n (Fb1R (S n)) q)) as (Bs & b & R0 & Run & Ge & B2 & Gap).
 unfold denZ in Gap. rewrite Out in Gap.
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Path Run)|]. split;[exact Next|].
 exists s,x,Bs,b,R0. exact (conj C (conj Ge (conj B2 (conj Gap eq_refl)))).
Qed.

Theorem left_site n B c :
 let k:=level n in 6<=k -> leftAt n B c -> exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (leanRearR k B) dst.
Proof.
 intros k K A1. destruct (left_shift n B c K A1) as (mid & R2 & At).
 pose proof (room_to_cross n K) as Room. pose proof (stop_exact k _ K eq_refl) as Which.
 destruct (select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ R2 P)|exact (conj Which End)].
Qed.
End lin3xt2_site.

Module lin3xt2_prod.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle
 lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e787_site
 lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Notation siteR := lin3xs4_stop.siteR.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Record rootG := mkG { gU:nat; gH:nat; gB:list run->list run; gF:lin3f27_link.front }.
Section Product.
Variable (n0:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Definition rearG (R:rootG) (B:list run) : list run := rearAfter d r (gU R) (gH R) (S (q-gU R)) (gB R B).
Definition walkB (dh:nat) (R:rootG) : nat := dh*(P+3)+gU R+3*P+12.
Definition WalkG (mm:nat) (R:rootG) : Prop := C<=gU R<=S C /\ gU R<q /\ exists dh,mm-gU R<=dh /\ dh+C<=S (S q) /\
 forall fr y s,fr<>FV -> Pnx P+39<=y -> y+walkB dh R+P+6<=limit P ->
  lin3h97_link.frontS 9 P fr (y+savedCount d r (gU R) (gH R) (mm-gU R)) s ->
  exists o l e y',lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (gF R,3) y' e /\ y<=y'+1 /\ y'<=y+walkB dh R /\ y+(mm-gU R)*(P+3)<=y'+1 /\
   forall X,den (rearAfter d r (gU R) (gH R) (mm-gU R) (gB R X)) 0inf=o (den X 0inf).
(* every root part of lin3xs4_product is a root part here *)
Definition ofOld (R:lin3xs4_product.rootD) : rootG := mkG (lin3xs4_product.rU R) (lin3xs4_product.rH R) (lin3xs4_product.baseOf P R) (lin3xs4_product.rF R).
Theorem old_root mm R : S q<=mm<=S (S q) -> lin3xs4_product.RootOK n0 mm R -> lin3v13_scan.guardsV d r (lin3xs4_product.rU R) (lin3xs4_product.rH R) (mm-lin3xs4_product.rU R) -> WalkG mm (ofOld R).
Proof.
 intros Mm ((U0 & Up) & Uq & Hh & Fr & Pay & Gd) Gv. pose proof (lin3i08_join.root_scale k) as Ed.
 split;[exact U0|]. split;[exact Uq|]. unfold ofOld,walkB. cbn [gU gH gB gF].
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gv) as Sv.
 destruct R as [u h pay sv f]. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv lin3xs4_product.rF] in *.
 assert (Um:u<mm) by lia.
 assert (Sv2:savedCount d r u (u/2) (mm-u)<=u/2+1).
 { destruct (mm-u) as [|a] eqn:E;[cbn [lin3e716_iter.savedCount];lia|]. change (savedCount d r u h (S a)<=u/2+1). lia. }
 pose proof (Nat.div_mod_eq u 2) as Dv.
 exists (match pay with None => mm-u | Some _ => S (mm-u) end).
 split;[destruct pay;lia|]. split;[destruct pay as [g|];[specialize (Up ltac:(discriminate));lia|lia]|].
 intros fr y s Nf Lo Hi F.
 assert (GB:rowGrow d r u mm<=(mm-u)*(P+3)+u+3*P+12) by (unfold lin3f27_link.rowGrow;rewrite Ed;clear - Sv2 Dv;lia).
 assert (F':lin3h97_link.frontS 9 (dP d) fr (y+savedCount d r u h (mm-u)) s) by (rewrite Ed;exact F).
 assert (H3:(mm-u)*(P+3)<=(match pay with None => mm-u | Some _ => S (mm-u) end)*(P+3)) by (apply Nat.mul_le_mono_r;destruct pay;lia).
 unfold lin3xs4_product.baseOf. cbn [lin3xs4_product.rPay lin3xs4_product.rSv]. destruct pay as [g|].
 - rewrite <-Ed in Pay.
   specialize (Gd fr y (y+P+3) Nf Lo ltac:(clear - GB Hi;rewrite Nat.mul_succ_l in Hi;lia)).
   destruct (lin3x47_link.row_afterP 9 d r u h mm sv g fr y y y s) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & Dn1);
    [rewrite Ed;exact Gd|exact Pay|exact Um|exact Hh|lia|exact Nf|exact F'|].
   exists o1,l1,e1,q1. rewrite Ed in M1,V1,Dn1. rewrite Fr in M1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|].
   split;[|split;[exact V1|exact Dn1]]. unfold lin3x47_link.growP in W1'. rewrite Ed in W1'. clear - W1' Sv2 Hh Dv. rewrite Nat.mul_succ_l. lia.
 - specialize (Gd fr y y Nf Lo ltac:(clear - GB Hi;lia)).
   destruct (lin3v13_link.row_afterV_lo 9 d r u h mm sv fr y y y s Gd Um Hh ltac:(lia) Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & Dn1).
   exists o1,l1,e1,q1. rewrite Ed in M1,V1,Dn1. rewrite Fr in M1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|]. split;[clear - W1' GB;lia|]. split;[exact V1|exact Dn1].
Qed.
(* the five-part form (lin3xs4_parts), with the root part a rootG *)
Definition RootLawG (Cr:nat) (R:rootG) : Prop := forall U c,lin3e786_fields.atRoot n U c -> exists dst,c -[tm]->+ dst /\ siteR n (rearG R (secondOut k Cr U)) dst.
End Product.
End lin3xt2_prod.
