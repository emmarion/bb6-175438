From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land
 e259_to_i38_budget e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e650_to_xv4_visit
 e674_to_i47_put e678_to_e716_rear e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e756_to_i22_rear e786_to_v10_fold
 f14_to_v07_marg i02_to_v14_face i05_to_w59_pinchs i47_to_v14_pinchs v14_to_v15_turn.
From BusyCoq Require BB62 TM.
From L3 Require lin3e221_loop.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e705_end.
Import lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter
 lin3e712_rest.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns
 lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation CrossThree := lin3e787_stop.CrossThree.
Local Notation frMP := lin3v14_twin.frMP.
Local Notation qeMP := lin3v14_twin.qeMP.
Theorem three_reading_pinch n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 4<=lin3v08_fold.uT n -> qeMP n+length gs+1<=lin3e714_train.limit (upperP k) ->
 (Nat.even (lin3v08_fold.uT n)=false -> gs<>[]) ->
 lin3f01_site.tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (frMP n) (qeMP n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Pos Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v14_twin.frMP,lin3v14_twin.qeMP,lin3v08_fold.uT in *. cbv zeta in *.
 destruct (lin3v16_threes.three_exit_pinch n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Ar
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 revert At Lim Pos.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));cbn [negb];intros At Lim Pos.
 - unfold lin3v04_pass.mergedR in At.
   destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
     (or_introl eq_refl) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - specialize (Pos eq_refl).
   destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[exfalso;exact (Pos eq_refl)|].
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
Local Opaque upperP.
Local Transparent upperP.
Theorem three_reading_fold n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=3 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 4<=lin3v08_fold.uT n -> lin3v08_fold.qeT n+length gs+1<=lin3e714_train.limit (upperP k) ->
 (Nat.even (lin3v08_fold.uT n)=true -> gs<>[]) ->
 lin3f01_site.tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (lin3v08_fold.frT n) (lin3v08_fold.qeT n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Pos Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v08_fold.frT,lin3v08_fold.qeT,lin3v08_fold.uT in *. cbv zeta in *.
 destruct (lin3v16_threes.three_exit_fold n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Ar
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 revert At Lim Pos.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)+2)));intros At Lim Pos.
 - specialize (Pos eq_refl).
   destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[exfalso;exact (Pos eq_refl)|].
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
 - unfold lin3v04_pass.mergedR in At.
   destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
     (or_introl eq_refl) At) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
