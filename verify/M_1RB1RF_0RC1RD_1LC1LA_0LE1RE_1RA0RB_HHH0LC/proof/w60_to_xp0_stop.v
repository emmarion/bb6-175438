(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e20_to_ex5_tie
 e227_to_e335_child e232_to_e493_land e259_to_i38_budget e343_to_e695_law e395_to_e761_measure e445_to_i49_final e448_to_f23_slots e450_to_xi2_site
 e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e56_to_e57_ev e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear
 e714_to_x04_gap e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut
 e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e89_to_e701_range ex4_to_xv5_root f14_to_v07_marg f17_to_h93_rows i02_to_v14_face
 i04_to_v06_grow i05_to_w59_pinchs i12_to_w12_guards i47_to_v14_pinchs v04_band_to_bsite v08_to_xs8_ladmarg v14_to_v15_turn v16_foldg_to_modes
 v16_to_xt6_lser v18_to_w43_level v20_to_xm9_room v21_cthree_to_cthree w12_to_w14_rootg w22_to_xh1_guard w26_to_xt4_ohead w41_to_xt7_root
 w45_to_w59_tail w58_to_xs8_ladfold xd9_to_xv3_route xm8_to_xu6_exit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w60_step.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3e699_guard lin3e671_law
 lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e137_cnt lin3e91_chain lin3e705_gate lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation profile := lin3e584_row.profile.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition uS n : nat := turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n))).
Lemma uS_uT n z : level n=z+7 -> lin3v08_fold.uT n=uS n+2.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (_ & _ & R). cbv zeta in R.
 assert (L:leftCount (S n)<=2) by (unfold leftCount;destruct (Nat.even _);lia).
 unfold lin3v08_fold.uT,uS,turnsLeft,lin3e705_gate.tailPairs.
 revert R L. generalize (lastTurn (level n)) (cntA (S n) false) (leftCount (S n)). intros q c l R L.
 replace (c-2*(18+4*q+2)-l) with ((c-2*(18+4*S q)-l)+2*2) by lia.
 rewrite Nat.div_add by lia. reflexivity.
Qed.
Lemma uS_four n z : level n=z+7 -> 4<=uS n.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (Nat.pow_nonzero 4 (5+z) ltac:(lia)) as P0.
 unfold uS,turnsLeft,leftCount,lin3e705_gate.tailPairs.
 revert R4 P0. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 P0.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even c);lia.
Qed.
Lemma qeSw_eq n : lin3w59_read.qeSw n=
 lin3e456_mar.sweep_size (S n)+5*PK (level n)+15+uS n*(PK (level n)+3)+(3+2*(lastTurn (level n)+2)).
Proof. reflexivity. Qed.
Theorem switch_sizes n z :
 level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 let qe:=lin3w59_read.qeSw n in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in
 let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T.
Proof.
 intros K k q C T qe gr gs.
 pose proof (uS_uT n z K) as E. unfold lin3v08_fold.uT,uS in E. fold k q in E.
 apply (lin3w11_size.stop_sizes n z qe (18+4*q+2) (S q) K);fold k q;[lia|lia| |];
  unfold qe;rewrite qeSw_eq;unfold uS;fold k q;rewrite E,Nat.mul_add_distr_r;
  generalize (turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)) (lin3e456_mar.sweep_size (S n));intros a b;lia.
Qed.
Theorem switch_room n z :
 level n=z+7 -> let k:=level n in let q:=lastTurn k in
 lin3w59_read.qeSw n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k).
Proof.
 intros K k q. destruct (switch_sizes n z K) as (_ & _ & A). cbv zeta in A. fold k q in A.
 pose proof (lin3w03_size.limit_up k z K) as L. pose proof (lin3w11_size.wide_half (lowD k 3) (lin3e504_hist.due k 0) q) as W.
 destruct (lin3v05_band.top_facts k z K) as (HF & _ & L1 & _ & _ & F1 & _). cbv zeta in HF,L1,F1.
 pose proof (lin3v06_coarse.dates_digits n z K) as (_ & _ & _ & D4). cbv zeta in D4. fold k q in D4.
 pose proof (Nat.Div0.mul_div_le q 2) as Q. pose proof (Nat.mul_le_mono_l 4 (2*P0K k+2) (4^(5+z)) ltac:(lia)) as M.
 revert A L W L1 D4 Q M F1. generalize (lin3w59_read.qeSw n) (wideMarker (lowD k 3) (lin3e504_hist.due k 0) q) (lin3e714_train.limit (upperP k)).
 generalize (dP (profile k (S z))) (4^(5+z)) (q/2) (4^(5+z)*(2*P0K k+2)). clearbody q. intros. lia.
Qed.
End lin3w60_step.

Module lin3xg0_pass.
(* The MergeFour stop of the pinch over any rear, when the merge leaves a shorter child and the number of turns is odd (switch_rear). *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e787_visit lin3e223_place lin3e368_origin
 lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space lin3e705_gate lin3e712_rest.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lastTurn lastRear previousGaps
 lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem switch_rear n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let u:=turnsLeft m (lin3e705_gate.tailPairs q) in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 6<=k -> chooseStop k q=MergeFour -> lin3w59_read.switchBand k q -> 4<=u -> Nat.even u=false -> 0<j ->
 lin3w59_read.qeSw n+j+1<=lin3e714_train.limit (upperP k) -> lin3w59_word.collideAt n q ->
 lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeFour -> lin3e787_pair.pairSite n q rear MergeFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE (lin3w59_read.qeSw n+j)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Band U4 Ue J0 Lim Coll Test Sel.
 destruct (lin3i05_law.two_left n K4) as (Ev & Two).
 destruct (lin3v06_coarse.coarse_turn6 n (level n-6) ltac:(lia)) as (_ & _ & Cnt).
 pose proof (lin3e700_space.room_to_cross n K7) as Room. cbv zeta in Room.
 destruct (lin3w59_tail.tail_switch_bandX n _ _ src Room Test Cnt Band Sel) as (mid & R1 & SX).
 destruct (lin3w59_word.switch_pass_word n _ _ mid Ev Two Room Cnt Test U4 Ue Coll SX) as (mid2 & R2 & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim,At.
 unfold lin3w59_read.qeSw in Lim|-*. cbv zeta in Lim|-*.
 set (S0:=lin3e456_mar.sweep_size (S n)+5*PK (level n)+16+turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n)))*(PK (level n)+3)+(3+2*(lastTurn (level n)+2))) in At.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 rewrite <-Len in Lim,J0|-*.
 destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[cbn [length] in J0;lia|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
 assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
 assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
 destruct (lin3i08_root.met_turn _ (S n) S0 g gs' _ mid2 P0 Tg1 Q64 L1 At) as (d1 & R3 & Pa1).
 destruct (lin3i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R4 & Pa2).
 unfold S0 in Pa2.
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ R2 (evstep_trans _ _ _ _ R3 R4))))|].
 match goal with |- context[lin3h97_link.frontS _ _ _ ?a] =>
   match type of Pa2 with lin3i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
 exact Pa2.
Qed.
Local Opaque upperP.
End lin3xg0_pass.

Module lin3xi9_pass.
(* A short word at pair two as a regular stop: the merge leaves a shorter child (switchTwo, 421..472) or falls in the older short band (360..412). Pinch
   and fold, both parities, any rear. *)
(* the saved gaps behind the word, any meter and any rear *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e787_visit lin3e223_place lin3e368_origin
 lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space lin3e705_gate lin3e712_rest.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lastTurn lastRear previousGaps
 lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma read_saved n M S0 rear (mid:Q*tape) : let k:=level n in let q:=lastTurn k in let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 6<=k -> 64<=S0 -> S0+j+1<=lin3e714_train.limit (upperP k) ->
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
Local Notation uT := lin3v08_fold.uT.
Local Opaque upperP.
Lemma pinch_qe n : let k:=level n in let q:=lastTurn k in
 lin3v14_twin.qeMP n=lin3e456_mar.sweep_size (S n)+3*PK k+(if Nat.even (uT n) then 10 else 9)+uT n*(PK k+3)+(3+2*(q+2)).
Proof. cbv zeta. unfold lin3v14_twin.qeMP. cbv zeta. destruct (Nat.even (uT n));lia. Qed.
Definition qeSF n : nat := let k:=level n in lin3v08_exit.shortSize k (uT n) (3+2*(lastTurn k+2)).
(* From a statement for every rear to `both`. *)

Lemma size_room n z M fr qe h : let k:=level n in let q:=lastTurn k in k=z+7 -> lin3ex4_pass.sizeP n z M fr qe h ->
 qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k).
Proof.
 intros k q Kz (_ & Hh & (W1 & W2) & _). pose proof (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z qe h Kz Hh W1 W2)))) as X. fold k q in X. lia.
Qed.
End lin3xi9_pass.

Module lin3xm8_stop.
(* The stop law for the pinch's CrossTwo up to R = 60/13 (X = 2^pK, y = measured k q, R = X/(1021 y)), any trail head. Front FE and size qeCrossP. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep lin3x05_site.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition twoLeanP (k:nat) : Prop := let q:=lastTurn k in
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo /\ (13*2^pK k<=60*1021*lin3e699_pin.measured k q)%Z.
End lin3xm8_stop.

Module lin3xp0_stop.
(* The stop law for the pinch's CrossThree with a lean head over the whole lean range 15/4 < R <= 5 (X = 2^pK, y = measured k q, R = X/(256*1021 y)). Front F1 and size lin3v21_cthree.qeTL. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep lin3x05_site.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occRear := lin3x05_site.occRear.
Local Notation tailSite := lin3f01_site.tailSite.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition threeWideP (k:nat) : Prop := let q:=lastTurn k in
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree /\ (15*256*1021*lin3e699_pin.measured k q<4*2^pK k)%Z.
(* pair site to trail, for the plain site and the occupied one *)
Lemma three_site n U c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3xp0_site.threeRoom n q ->
 lin3e787_site.siteAt n U c -> exists dst,c -[tm]->* dst /\ tailSite n q (lin3e787_visit.lastRear k U) lin3e787_stop.CrossThree dst.
Proof.
 intros k q K Stop Rm (_ & _ & Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xp0_site.tail_three_strip n q _ c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) Test Rm Site).
Qed.
Lemma three_siteO n U c : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3xp0_site.threeRoom n q ->
 occSite n U c -> exists dst,c -[tm]->* dst /\ tailSite n q (occRear k U) lin3e787_stop.CrossThree dst.
Proof.
 intros k q K Stop Rm (_ & Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xp0_site.tail_three_strip n q _ c (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) Test Rm Site).
Qed.
End lin3xp0_stop.
