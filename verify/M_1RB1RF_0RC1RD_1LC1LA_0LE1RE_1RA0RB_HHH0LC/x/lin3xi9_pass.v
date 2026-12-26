From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e368_origin lin3e456_mar lin3e504_hist lin3e659_bound lin3e699_guard lin3e700_space lin3e701_range lin3e705_end lin3e705_gate lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3f27_link lin3h97_link lin3i03_front lin3i03_meter lin3i05_law lin3i08_pass lin3i08_root lin3r_rules lin3v06_coarse lin3w59_tail lin3w59_word lin3w59_read lin3w60_step lin3ex4_pass lin3x05_site lin3xi9_exit lin3e714_reserve lin3e20_zone lin3v06_coarse lin3v04_band lin3x48_switch lin3i47_metfront lin3v08_exit lin3v08_fold lin3v14_twin lin3v14_face lin3ex4_pass lin3w23_marker lin3w11_size lin3v08_fold lin3e83_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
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
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e368_origin lin3e35_kap lin3e700_space lin3e705_end lin3e787_site lin3e91_chain lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space lin3e705_gate lin3e712_rest.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
(* lin3xi9_pass (S2, S3): THE SHORT WORD AT PAIR TWO as a regular stop: the merge leaves a shorter child (switchTwo, 421..472) or the older short band (360..412);
   pinch and fold, both parities, any rear, in the form lin3xg0_reg.step_of_stop takes. *)
Definition shortTwo k q : Prop := lin3x48_switch.switchTwo k q \/ lin3v04_band.shortBand k q.
Lemma short_two_stop k q : shortTwo k q -> chooseStop k q=MergeTwo.
Proof. intros [B|B];[exact (lin3x48_switch.switch_two_stop k q B)|exact (lin3v04_band.short_stop k q B)]. Qed.
Theorem tail_short_two n rear (c:Q*tape) : let k:=level n in let q:=lastTurn k in
 7<=k -> shortTwo k q -> lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeTwo -> lin3e787_pair.pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ lin3v08_site.shortSiteX n q rear dst.
Proof.
 intros k q K [B|B] Test Site.
 - exact (lin3x48_switch.tail_switch_baseX n q rear c (lin3e700_space.room_to_cross n K) Test (lin3x48_switch.switch_two_deficit k K B) Site).
 - exact (lin3v08_site.tail_short_baseX n q rear c (lin3e700_space.room_to_cross n K) Test (lin3v04_band.short_deficit k K B) Site).
Qed.
Local Transparent upperP.
(* the saved gaps behind the word, any meter and any rear *)
Lemma read_saved n M S0 rear (mid:Q*tape) : let k:=level n in let q:=lastTurn k in let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 7<=k -> 64<=S0 -> S0+j+1<=lin3e714_train.limit (upperP k) ->
 lin3i03_meter.metAt M (S n) (lin3e714_reserve.margin 9 (lin3e93_sweep.p4 (upperP k)) lin3e93_sweep.K1 0 S0 3) (den (lin3e20_zone.trailRuns (previousGaps k q) rear)) mid ->
 exists dst,mid -[tm]->* dst /\ lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (S0+j)) (den rear) dst.
Proof.
 intros k q j K7 Q64 Lim At. unfold j in *. clear j. subst q. subst k.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim,At|-*.
 rewrite <-Len in Lim|-*.
 exact (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(lia) (or_introl eq_refl) At).
Qed.
Local Opaque upperP.
Local Notation uT := lin3v08_fold.uT.
Lemma pinch_qe n : let k:=level n in let q:=lastTurn k in
 lin3v14_twin.qeMP n=lin3e456_mar.sweep_size (S n)+3*PK k+(if Nat.even (uT n) then 10 else 9)+uT n*(PK k+3)+(3+2*(q+2)).
Proof. cbv zeta. unfold lin3v14_twin.qeMP. cbv zeta. destruct (Nat.even (uT n));lia. Qed.
Theorem pinch_short_rear n rear (c:Q*tape) : let k:=level n in let q:=lastTurn k in let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> shortTwo k q -> 4<=uT n -> lin3v14_twin.qeMP n+j+1<=lin3e714_train.limit (upperP k) ->
 lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeTwo -> lin3e787_pair.pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter (S n) (Fb1R (S n))) (S n) (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (lin3v14_twin.qeMP n+j)) (den rear) dst.
Proof.
 intros k q j K4 K7 B U4 Lim Test Site.
 destruct (tail_short_two n rear c K7 B Test Site) as (a & R1 & X). fold k q in X.
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (_ & _ & Cnt). fold k q in Cnt.
 pose proof Test as Test0. cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Test0. destruct Test0 as (_ & En & Bad).
 destruct (lin3xi9_exit.pinch_short_exit n q rear a K4 (lin3e700_space.room_to_cross n K7) Cnt En Bad U4 X) as (b & R2 & M).
 fold k in M. change (turnsLeft (S n) (18+4*q+2)) with (uT n) in M. pose proof (pinch_qe n) as E. cbv zeta in E. fold k q in E. rewrite <-E in M.
 assert (Q64:64<=lin3v14_twin.qeMP n) by (rewrite E;unfold lin3e456_mar.sweep_size;pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia)));unfold PK in *;lia).
 destruct (read_saved n _ _ rear b K7 Q64 Lim M) as (dst & R3 & At).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 (progress_evstep_trans _ _ _ _ R2 R3))|exact At].
Qed.
Definition qeSF n : nat := let k:=level n in lin3v08_exit.shortSize k (uT n) (3+2*(lastTurn k+2)).
Theorem fold_short_rear n rear (c:Q*tape) : let k:=level n in let q:=lastTurn k in let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> shortTwo k q -> 4<=uT n -> qeSF n+j+1<=lin3e714_train.limit (upperP k) ->
 lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeTwo -> lin3e787_pair.pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width (S n) (Fb1R (S n))) (S n) (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (qeSF n+j)) (den rear) dst.
Proof.
 intros k q j K4 K7 B U4 Lim Test Site.
 destruct (tail_short_two n rear c K7 B Test Site) as (a & R1 & X). fold k q in X.
 destruct (lin3v06_coarse.coarse_turn n (k-7) ltac:(unfold k in *;lia)) as (_ & _ & Cnt). fold k q in Cnt.
 pose proof Test as Test0. cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Test0. destruct Test0 as (_ & En & Bad).
 destruct (lin3v08_exit.short_exit n q rear a K4 (lin3e700_space.room_to_cross n K7) Cnt En Bad U4 X) as (b & R2 & M).
 assert (Q64:64<=qeSF n) by (unfold qeSF,lin3v08_exit.shortSize;cbv zeta;pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia)));fold k;unfold PK in *;destruct (Nat.even (uT n));lia).
 destruct (read_saved n _ _ rear b K7 Q64 Lim M) as (dst & R3 & At).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ R1 (progress_evstep_trans _ _ _ _ R2 R3))|exact At].
Qed.
(* from a statement for every rear to `both` *)
Lemma both_of_rear n M fr qe : let k:=level n in let q:=lastTurn k in chooseStop k q=MergeTwo ->
 (forall rear (c:Q*tape),lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeTwo -> lin3e787_pair.pairSite n q rear MergeTwo c ->
  exists dst,c -[tm]->+ dst /\ lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) dst) ->
 lin3ex4_pass.both n M fr qe.
Proof.
 intros k q Stop Rd. split.
 - unfold lin3v15_faceg.lastPass. cbv zeta. intros U c Site. fold k q. pose proof Site as (_ & _ & Test & Sel). fold k q in Test,Sel. rewrite Stop in Test,Sel. cbn [selected] in Sel. exact (Rd _ c Test Sel).
 - unfold lin3x05_pass.lastPassO. cbv zeta. intros U c Site. fold k q. pose proof Site as (_ & Test & Sel). fold k q in Test,Sel. rewrite Stop in Test,Sel. cbn [selected] in Sel. exact (Rd _ c Test Sel).
Qed.
Lemma size_room n z M fr qe h : let k:=level n in let q:=lastTurn k in k=z+7 -> lin3ex4_pass.sizeP n z M fr qe h ->
 qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k).
Proof.
 intros k q Kz (_ & Hh & (W1 & W2) & _). pose proof (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z qe h Kz Hh W1 W2)))) as X. fold k q in X. lia.
Qed.
Theorem pinch_short_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> k mod 4=2 -> shortTwo k q ->
 lin3ex4_pass.both n (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) /\
 lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2).
Proof.
 intros n k q Kz Z1 K4 B. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw. pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v14_twin.qeMP n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) (if Nat.even (uT n) then 8 else 7));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_pinch n0 z K4 N4)];
   unfold lin3v14_twin.qeMP;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 split;[|exact Sz]. apply (both_of_rear n _ _ _ (short_two_stop k q B)). intros rear c Test Sel.
 exact (pinch_short_rear n rear c K4 K B U2 (size_room n z _ _ _ _ Kz Sz) Test Sel).
Qed.
Theorem fold_short_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> k mod 4=3 -> shortTwo k q ->
 lin3ex4_pass.both n (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (qeSF n) /\
 lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (qeSF n) (18+4*q+2).
Proof.
 intros n k q Kz Z1 K4 B. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (qeSF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) (if Nat.even (uT n) then 7 else 8));[clear;lia|discriminate| | | | | |exact (lin3ex4_pass.cap_fold n0 z K4 N4)];
   unfold qeSF,lin3v08_exit.shortSize;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);destruct (Nat.even (uT n));clear;lia. }
 split;[|exact Sz]. apply (both_of_rear n _ _ _ (short_two_stop k q B)). intros rear c Test Sel.
 exact (fold_short_rear n rear c K4 K B U2 (size_room n z _ _ _ _ Kz Sz) Test Sel).
Qed.
