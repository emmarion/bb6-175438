(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_to_e213_contact
 e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e331_pack_to_pack e33_to_e115_p10 e395_to_e761_measure
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e56_to_e57_ev e650_to_xv4_visit e674_to_i47_put
 e678_to_e716_rear e708_to_x04_series e714_to_x04_gap e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill
 e756_to_i22_rear e758_to_i03_fold e786_to_v10_fold e82_to_e456_cap e84_to_zq_form f11_to_f80_f12_child f15_to_w59_price f17_to_h93_rows
 h94_to_x28_fser i02_to_v14_face i05_to_w59_pinchs i47_to_v14_pinchs v14_to_v15_turn v16_to_xt6_lser.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v16_four.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place
 lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e137_cnt lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest.
Local Notation CrossFour := lin3e787_stop.CrossFour.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma turns_any n x :
 let q:=lastTurn (level n) in let v:=turnsLeft (S n) (18+4*q+x) in
 x<=3 -> lin3v08_fold.uT n<=v+1 /\ v<=lin3v08_fold.uT n+2.
Proof.
 cbv zeta. intro X. unfold lin3v08_fold.uT,lin3e705_end.turnsLeft.
 generalize (cntA (S n) false),(lin3e705_end.leftCount (S n)),(lastTurn (level n)). intros c l q.
 pose proof (Nat.div_mod_eq (c-2*(18+4*q+2)-l) 2) as E1.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*q+2)-l) 2 ltac:(lia)) as E2.
 pose proof (Nat.div_mod_eq (c-2*(18+4*q+x)-l) 2) as E3.
 pose proof (Nat.mod_upper_bound (c-2*(18+4*q+x)-l) 2 ltac:(lia)) as E4.
 revert E1 E2 E3 E4.
 generalize ((c-2*(18+4*q+2)-l)/2),((c-2*(18+4*q+2)-l) mod 2),((c-2*(18+4*q+x)-l)/2),((c-2*(18+4*q+x)-l) mod 2).
 intros. lia.
Qed.
Definition uFour n : nat := turnsLeft (S n) (18+4*lastTurn (level n)+3).
Definition qeFourP n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 lin3e456_mar.sweep_size m+4*PK k+11+uFour n*(PK k+3)+S (S (3+2*(q+2))).
Local Transparent upperP.
Theorem four_reading_pinch n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_guard.tailArith k q CrossFour ->
 4<=uFour n -> qeFourP n+length gs<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (qeFourP n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim (h & a & t & g & R & TD & _ & At).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two).
 pose proof TD as (_ & s & mm & _ & TDm). cbv zeta in TDm. destruct TDm as (Hh & _).
 unfold uFour in U4. unfold qeFourP,uFour in *. cbv zeta in *.
 replace (18+4*lastTurn (level n)+3) with h in * by lia.
 destruct (lin3v16_pinch4.met_four_word n (lastTurn (level n)) rear (Fb1R (S n)) h a t g R src Ev Two K7
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) eq_refl Stop Ar U4 TD At) as (mid & Run & Ht & En).
 rewrite Ht in En.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 match type of En with lin3i44_pass.enteredM _ _ _ ?a _ _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
   (or_introl eq_refl) En) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Definition qeFourF n : nat :=
 let k:=level n in let q:=lastTurn k in
 4*PK k+12+uFour n*(PK k+3)+S (S (3+2*(q+2))).
Local Transparent upperP.
Theorem four_reading_fold n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=3 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossFour -> lin3f01_guard.tailArith k q CrossFour ->
 4<=uFour n -> qeFourF n+length gs<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (qeFourF n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Ts.
 unfold uFour in U4. unfold qeFourF,uFour in *. cbv zeta in *.
 destruct (lin3v16_fold4.four_exit_fold n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Ar
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & En).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 match type of En with lin3i44_pass.enteredM _ _ _ ?a _ _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
   (or_introl eq_refl) En) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
End lin3v16_four.

Module lin3v16_foldg.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e96_ind lin3e91_chain
 lin3e478_moves lin3e705_end lin3e331_unit lin3f01_trail lin3e707_train lin3f10_guard lin3f11_walk lin3e216_room lin3f14_child lin3e709_walk
 lin3e707_token lin3e223_place lin3e20_zone lin3h96_series lin3h94_fold lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i39_walk
 lin3e93_sweep.
Local Opaque lin3f01_enter.trailIndex headFits lin3e699_pin.measured.
Theorem fold_entered n h a t g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in let b:=Nat.even u in
 Nat.even m=true -> leftCount m=1 ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) ->
 2*t+2*u<=cntA m false+2 -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 4<=u -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m (Fb1R m)) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe+3=PK k+7+u*(PK k+3)+t /\
  (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3e395_band.initial_width m (Fb1R m)) m b qe c R dst.
Proof.
 intros m k u b Ev One Ser Sm Xa N0 U4 Pay Cap At.
 destruct (met_final_foldO false n (Fb1R m) h a t g R src Ev One Xa N0 At) as (c2 & R2 & F).
 destruct (met_pass_frontO false n (Fb1R m) h a t g R c2 Ev One F) as (mid & R3 & Fr).
 set (Qe:=fun e:sst=>exists qe c,qe+3=PK k+7+u*(PK k+3)+t /\
   (64<=qe /\ qe+4*PK k+16<=lin3e707_train.ceiling k) /\
   (b=false -> c=lin3e105_skel.rN g) /\ (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
   lin3i39_walk.entryR 9 (p4 (upperP (S m+2))) b qe c e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (rearRunsO false n h a t g R) 0inf=ob (den R 0inf)).
 { intros d0 [P D0].
   change (S m+2) with k in D0.
   assert (K:3<=k) by (unfold k,level;lia).
   pose proof (count_smallO false n) as Cs. fold m k in Cs.
   assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,One;reflexivity).
   rewrite Ts in Ser.
   destruct (large_scale k K) as (Big & B1 & B2).
   assert (R8:rOK 8) by (unfold rOK;lia).
   assert (R9:rOK (8+1)) by (unfold rOK;lia).
   assert (Ub:u<=P0K k) by lia. assert (Tb:t<=P0K k) by (clear - Big Cs Sm U4 k m u; lia).
   assert (PKe:PK k=2*P0K k+2) by reflexivity.
   assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
   { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
   assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
   { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. (clear - k; lia). }
   assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
   assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
   assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
   pose proof (snug_r _ _ _ _ _ _ D0) as D1.
   destruct (series_walkR 8 k g t _ u _ R8 K Ser false (PK k+7) d0
     ltac:(lia) ltac:((clear - Big Cl Mu PKe Tb k u; lia)) D1) as (d1 & w1 & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
   change (lastSide false u) with b in Lv,I.
   assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
   { apply compare_p4. unfold upperP,Pnx. lia. }
   pose proof (proj1 (proj1 (last_gap k K))) as Glo.
   assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;(clear - k; lia)).
   destruct (gap_entryR 8 k b w1 xs g (p4 (upperP k)) d1 R8 R9 K ltac:((clear - Big PKe U4 UPe W0 k m u; lia)) ltac:(destruct b;(clear - Big Cl Cs I Mu PKe Sm U4 UPe k m u; lia)) Bx Up
     (lift_ok 8 (upperP k) w1 R8 ltac:(lia))
     ltac:((clear - Cap Glo Pay k; lia)) Lv) as (e1 & V4 & Me).
   pose proof (StepM_trans _ _ _ _ _ _ _ Step (trainM_ok _ _ _ V4)) as Run.
   do 2 eexists. exists e1. split;[exact Run|]. split.
   - exists (w1+length xs+(if b then 0 else 1)),(resE b xs g).
     split;[destruct b;(clear - I k u; lia)|]. split;[destruct b;(clear - Big Cl Cs I Mu PKe Sm U4 UPe W0 k m u; lia)|].
     split;[unfold resE;destruct b;[discriminate|reflexivity]|].
     split;[unfold resE;destruct b;[destruct xs|];auto|].
     change (S m+2) with k. exact Me.
   - symmetry. cbv beta. rewrite <-markers,<-(Eq R). reflexivity. }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den R) mid St Fr) as (dst & R4 & (e & W & G & t' & (qe & c & Sz & Qb & Cf & Cc & Me) & Rp & Ec & Mt)).
 exists dst,qe,c.
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4)|].
 split;[exact Sz|]. split;[exact Qb|]. split;[exact Cf|]. split;[exact Cc|].
 exists e,W,G,t'. exact (conj Me (conj Rp (conj Ec Mt))).
Qed.
End lin3v16_foldg.

Module lin3v16_modes.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place
 lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest.
Local Notation CrossOne := lin3e787_stop.CrossOne.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition uOne n : nat := turnsLeft (S n) (18+4*lastTurn (level n)).
Definition frOneP n : lin3f27_link.front :=
 if Nat.even (uOne n) then lin3f27_link.FE else lin3f27_link.F1.
Definition qeOneP n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 lin3e456_mar.sweep_size m+PK k+3+uOne n*(PK k+3)+(3+2*(q+2)).
Local Transparent upperP.
Theorem one_reading_pinch n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_guard.tailArith k q CrossOne ->
 4<=uOne n -> qeOneP n+length gs<=lin3e714_train.limit (upperP k) ->
 (Nat.even (uOne n)=false -> gs<>[]) ->
 lin3f01_site.tailSite n q rear CrossOne src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (frOneP n) (qeOneP n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Pos (h & a & t & g & R & TD & Pay & At).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two).
 pose proof (lin3e700_space.room_to_cross n K7) as Room.
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & Hg & HR).
 pose proof (lin3f16_gates.previous_gates (level n) _ K7 eq_refl (proj1 Room)) as Gt.
 destruct (lin3f16_price.carried_token (level n) _ _ s mm ltac:(lia) Gt CD) as ((T1 & T2) & T3).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s mm)-2)%Z).
 { rewrite Hg. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. clear;lia. }
 rewrite <-Eg in T1,T2,T3.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact T3. }
 pose proof (lin3e787_stop.stop_exact (level n) _ K7 eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Bad.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 pose proof (lin3e213_train.four_pos (upperP (level n))) as Fp.
 subst h t a.
 destruct (lin3v16_one.met_one_pinch n (lastTurn (level n)) (Fb1R (S n)) g R src Ev Two Room
   (lin3f01_site.last_room n K7) Gt Bad Ar U4 Pay ltac:(lia) At)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En).
 rewrite Rg in Cf,Cc.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. clear - Big;lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 rewrite HR in En.
 unfold frOneP,qeOneP,uOne in *. cbv zeta in *.
 rewrite <-Sz in Lim|-*.
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n))));cbn [negb] in *.
 - destruct (lin3i47_metfront.met_entered_any _ (S n) false qe c _ _ mid P0 Tg Q64 Lim
     (or_introl (Cf eq_refl)) En) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - destruct (lin3i47_metfront.met_entered_any _ (S n) true qe c _ _ mid P0 Tg Q64 Lim
     (or_intror (Pos eq_refl)) En) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
Definition frOneF n : lin3f27_link.front :=
 if Nat.even (uOne n) then lin3f27_link.F1 else lin3f27_link.FE.
Definition qeOneF n : nat :=
 let k:=level n in let q:=lastTurn k in PK k+4+uOne n*(PK k+3)+(3+2*(q+2)).
Local Transparent upperP.
Theorem one_reading_fold n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=3 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossOne -> lin3f01_guard.tailArith k q CrossOne ->
 4<=uOne n -> qeOneF n+length gs<=lin3e714_train.limit (upperP k) ->
 (Nat.even (uOne n)=true -> gs<>[]) ->
 lin3f01_site.tailSite n q rear CrossOne src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) (frOneF n) (qeOneF n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Ar U4 Lim Pos (h & a & t & g & R & TD & Pay & At).
 destruct (lin3i16_three.three_left n K4) as (Ev & One).
 pose proof (lin3e700_space.room_to_cross n K7) as Room.
 pose proof TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & Hg & HR).
 pose proof (lin3f16_gates.previous_gates (level n) _ K7 eq_refl (proj1 Room)) as Gt.
 destruct (lin3f16_price.carried_token (level n) _ _ s mm ltac:(lia) Gt CD) as ((T1 & T2) & T3).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s mm)-2)%Z).
 { rewrite Hg. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. clear;lia. }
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
 destruct (lin3v16_foldg.fold_entered n _ _ _ g R src Ev One Ser Sm Xa N U4 Pay ltac:(lia) At)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En).
 rewrite Rg in Cf,Cc.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim|-*.
 rewrite HR in En.
 unfold frOneF,qeOneF,uOne in *. cbv zeta in *.
 replace (PK (level n)+4+turnsLeft (S n) (18+4*lastTurn (level n))*(PK (level n)+3)+(3+2*(lastTurn (level n)+2)))
   with qe in * by (clear - Fp Hg Sz T1;lia).
 destruct (Nat.even (turnsLeft (S n) (18+4*lastTurn (level n)))).
 - destruct (lin3i47_metfront.met_entered_any _ (S n) true qe c _ _ mid P0 Tg Q64 Lim
     (or_intror (Pos eq_refl)) En) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
 - destruct (lin3i47_metfront.met_entered_any _ (S n) false qe c _ _ mid P0 Tg Q64 Lim
     (or_introl (Cf eq_refl)) En) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Local Opaque upperP.
End lin3v16_modes.
