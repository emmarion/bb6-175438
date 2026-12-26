(* lin3xs6_z_v16_modes: lin3v16_modes WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v16_modes. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e213_train lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e72_ind lin3e787_stop lin3e91_chain lin3f01_guard lin3f01_site lin3f16_gates lin3f16_price lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i16_three lin3xs6_z_i16_three lin3i18_cap lin3i22_rear lin3i47_metfront lin3xs6_z_i47_metfront lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v05_step lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v10_fold lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_size lin3xs6_z_v14_size lin3v16_foldg lin3xs6_z_v16_foldg lin3v16_four lin3xs6_z_v16_four lin3v16_one lin3xs6_z_v16_one.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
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
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest.
From L3 Require Import lin3e787_stop.
From L3 Require Import lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest.
From L3 Require Import lin3v16_modes.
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
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3xs6_z_v14_face.stopPass.
Local Notation guardsF := lin3xs6_z_v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossOne := lin3e787_stop.CrossOne.
Local Transparent upperP.
Theorem one_reading_pinch n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_guard.tailArith k q CrossOne ->
 4<=uOne n -> qeOneP n+length gs<=lin3e714_train.limit (upperP k) ->
 (Nat.even (uOne n)=false -> gs<>[]) ->
 lin3f01_site.tailSite n q rear CrossOne src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) (frOneP n) (qeOneP n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Pos (h & a & t & g & R & TD & Pay & At).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two).
 pose proof (lin3e700_space.room_to_cross n K7) as Room.
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & Hg & HR).
 pose proof (lin3f16_gates.previous_gates (level n) _ K7 eq_refl (proj1 Room)) as Gt.
 destruct (lin3f16_price.carried_token (level n) _ _ s mm ltac:(lia) Gt CD) as ((T1 & T2) & T3).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s mm)-2)%Z).
 { rewrite Hg. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in T1,T2,T3.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact T3. }
 pose proof (lin3e787_stop.stop_exact (level n) _ K7 eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Bad.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 pose proof (lin3e213_train.four_pos (upperP (level n))) as Fp.
 subst h t a.
 destruct (lin3xs6_z_v16_one.met_one_pinch n (lastTurn (level n)) (Fb1R (S n)) g R src Ev Two Room
   (lin3f01_site.last_room n K7) Gt Bad Ar U4 Pay ltac:(lia) At)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En).
 rewrite Rg in Cf,Cc.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 rewrite HR in En.
 unfold frOneP,qeOneP,uOne in *. cbv zeta in *.
 rewrite <-Sz in Lim|-*.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n))));cbn [negb] in *.
 - destruct (lin3xs6_z_i47_metfront.met_entered_any _ (S n) false qe c _ _ mid P0 Tg Q64 Lim
     (or_introl (Cf eq_refl)) En) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - destruct (lin3xs6_z_i47_metfront.met_entered_any _ (S n) true qe c _ _ mid P0 Tg Q64 Lim
     (or_intror (Pos eq_refl)) En) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Theorem stop_pass_crossOne_pinch n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_site.tailGuard n q CrossOne ->
 lin3f01_guard.tailArith k q CrossOne -> 4<=uOne n ->
 qeOneP n+j<=lin3e714_train.limit (upperP k) -> (Nat.even (uOne n)=false -> 0<j) -> lin3v14_cross.rootF n ->
 stopPass n z (lin3i08_pass.startMeter m (Fb1R m)) (frOneP n) (qeOneP n) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K Stop Tg Ar U4 Lim Pos Rt.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 subst m j. subst k. subst q C.
 unfold lin3xs6_z_v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (one_reading_pinch n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3xs6_z_v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len. exact At.
Qed.
Theorem front_oneP n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z (frOneP n) (qeOneP n) (S q) h lo hi HI fs -> frontF n z (qeOneP n) (S q).
Proof.
 intros k q K Gd. destruct (lin3v16_four.turns_any n 0 ltac:(lia)) as [T1 T2]. cbv zeta in T1,T2.
 replace (18+4*lastTurn (level n)+0) with (18+4*lastTurn (level n)) in T1,T2 by lia. fold (uOne n) in T1,T2.
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold k,level in K;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 apply (lin3xs6_z_v14_size.front_band n z _ _ h lo hi HI fs (uOne n) K Gd);
  try lia; unfold qeOneP,lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC; cbv zeta;
  subst k q; revert S1 EP;
  generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))),(uOne n*(PK (level n)+3));
  intros lp vX S1 EP; lia.
Qed.
Theorem cross_one_pinch_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_site.tailGuard n q CrossOne ->
 lin3f01_guard.tailArith k q CrossOne -> 4<=uOne n ->
 qeOneP n+j<=lin3e714_train.limit (upperP k) -> (Nat.even (uOne n)=false -> 0<j) -> lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z (frOneP n) (qeOneP n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc Stop Tg Ar U4 Lim Pos Rt Ew Sh Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (O:Nat.odd (S n)=true).
 { apply lin3v05_step.odd_two. replace (n+4) with k by (unfold k,level;lia). exact K4. }
 exact (lin3xs6_z_v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossOne_pinch n z K4 ltac:(fold k;lia) Stop Tg Ar U4 Lim Pos Rt) Gd
   (front_oneP n z _ lo hi HI fs Ek Gd)
   (lin3v05_end.cap_step n (S z) ltac:(lia) O) Start Nx).
Qed.
Local Transparent upperP.
Theorem one_reading_fold n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_guard.tailArith k q CrossOne ->
 4<=uOne n -> qeOneF n+length gs<=lin3e714_train.limit (upperP k) ->
 (Nat.even (uOne n)=true -> gs<>[]) ->
 lin3f01_site.tailSite n q rear CrossOne src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) (frOneF n) (qeOneF n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Pos (h & a & t & g & R & TD & Pay & At).
 destruct (lin3i16_three.three_left n K4) as (Ev & One).
 pose proof (lin3e700_space.room_to_cross n K7) as Room.
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & Hg & HR).
 pose proof (lin3f16_gates.previous_gates (level n) _ K7 eq_refl (proj1 Room)) as Gt.
 destruct (lin3f16_price.carried_token (level n) _ _ s mm ltac:(lia) Gt CD) as ((T1 & T2) & T3).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s mm)-2)%Z).
 { rewrite Hg. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in T1,T2,T3.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact T3. }
 pose proof (lin3e787_stop.stop_exact (level n) _ K7 eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Bad.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 pose proof (lin3e213_train.four_pos (upperP (level n))) as Fp.
 subst h t a.
 destruct (lin3v16_one.one_series n (lastTurn (level n)) g Room (lin3f01_site.last_room n K7) Gt Bad Ar Pay)
   as (Ser & U1 & Sm & A4 & Xa & N).
 destruct (lin3xs6_z_v16_foldg.fold_entered n _ _ _ g R src Ev One Ser Sm Xa N U4 Pay ltac:(lia) At)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En).
 rewrite Rg in Cf,Cc.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 rewrite HR in En.
 unfold frOneF,qeOneF,uOne in *. cbv zeta in *.
 replace (PK (level n)+4+turnsLeft (S n) (18+4*lastTurn (level n))*(PK (level n)+3)+(3+2*(lastTurn (level n)+2)))
   with qe in * by lia.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)))).
 - destruct (lin3xs6_z_i47_metfront.met_entered_any _ (S n) true qe c _ _ mid P0 Tg Q64 Lim
     (or_intror (Pos eq_refl)) En) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - destruct (lin3xs6_z_i47_metfront.met_entered_any _ (S n) false qe c _ _ mid P0 Tg Q64 Lim
     (or_introl (Cf eq_refl)) En) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Theorem stop_pass_crossOne_fold n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_site.tailGuard n q CrossOne ->
 lin3f01_guard.tailArith k q CrossOne -> 4<=uOne n ->
 qeOneF n+j<=lin3e714_train.limit (upperP k) -> (Nat.even (uOne n)=true -> 0<j) -> lin3v14_cross.rootF n ->
 stopPass n z (lin3e395_band.initial_width m (Fb1R m)) (frOneF n) (qeOneF n) (S q) (mk2 C).
Proof.
 intros m k q C j K4 K Stop Tg Ar U4 Lim Pos Rt.
 unfold lin3v14_cross.rootF in Rt. cbv zeta in Rt. destruct Rt as (First & Cq & Toll & Hx).
 subst m j. subst k. subst q C.
 unfold lin3xs6_z_v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 pose proof (lin3f01_site.site_tail n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (one_reading_fold n _ c1 K4 K Stop Ar U4 ltac:(rewrite Len;exact Lim)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3xs6_z_v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 rewrite <-Len. exact At.
Qed.
Theorem front_oneF n z h lo hi HI fs :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> guardsF n z (frOneF n) (qeOneF n) (S q) h lo hi HI fs -> frontF n z (qeOneF n) (S q).
Proof.
 intros k q K Gd. destruct (lin3v16_four.turns_any n 0 ltac:(lia)) as [T1 T2]. cbv zeta in T1,T2.
 replace (18+4*lastTurn (level n)+0) with (18+4*lastTurn (level n)) in T1,T2 by lia. fold (uOne n) in T1,T2.
 apply (lin3xs6_z_v14_size.front_band n z _ _ h lo hi HI fs (uOne n) K Gd);
  try lia; unfold qeOneF; cbv zeta; subst k q; lia.
Qed.
Theorem cross_one_fold_all n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_site.tailGuard n q CrossOne ->
 lin3f01_guard.tailArith k q CrossOne -> 4<=uOne n ->
 qeOneF n+j<=lin3e714_train.limit (upperP k) -> (Nat.even (uOne n)=true -> 0<j) -> lin3v14_cross.rootF n ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z (frOneF n) (qeOneF n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc Stop Tg Ar U4 Lim Pos Rt Ew Sh Gd Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 exact (lin3xs6_z_v14_face.face_step n0 z _ _ _ _ _ src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (stop_pass_crossOne_fold n z K4 ltac:(fold k;lia) Stop Tg Ar U4 Lim Pos Rt) Gd
   (front_oneF n z _ lo hi HI fs Ek Gd) Cap Start Nx).
Qed.
