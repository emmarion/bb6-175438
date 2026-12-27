(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e202_to_i05_turn
 e20_to_ex5_tie e227_to_e335_child e232_to_e493_land e259_to_i38_budget e343_to_e695_law e38_to_e772_index e395_to_e761_measure e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e547_to_h17_limit e56_to_e57_ev e648_to_x93_return
 e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e714_to_x04_gap e715_to_v19_ctwo e725_space_to_space e72_to_e76_stop e732_to_v12_mid
 e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold
 e82_to_e456_cap e83_to_e89_tokj f14_to_v07_marg f17_to_h93_rows i02_to_v14_face i03_to_zf0_contact i04_to_v06_grow i04_to_x47_face i05_to_w59_pinchs
 i12_to_w12_guards i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn v15_to_x01_empty v16_foldg_to_modes v18_to_w43_level v18_to_xf4_cut
 v20_to_xm9_room v21_cthree_to_cthree w12_to_w14_rootg w22_to_xh1_guard w26_to_xt4_ohead w41_to_xt7_root.
From L3 Require lin3v16_cthree lin3x47_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w18_pinch.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e548_cut lin3e668_law lin3e695_law lin3e41_tow lin3e221_loop lin3r_rules lin3e20_zone
 lin3e699_pin lin3e699_guard lin3e696_law lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e504_hist.
Local Notation FE := lin3f27_link.FE.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps
 lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma root_front k C : 6<=k -> lin3e548_cut.firstOver k C -> 12<=C ->
 exists f,lin3i42_link.botG (FE,3) (lin3e720_land.slots k C)=(f,3).
Proof.
 intros K F L. pose proof (Nat.mod_upper_bound C 4 ltac:(lia)) as B.
 destruct (C mod 4) as [|[|[|[|x]]]] eqn:E;[| | | |exfalso;lia].
 - eexists. exact (proj2 (lin3v15_root.root_slots_zeroG k C K F L E)).
 - eexists. exact (proj2 (lin3v10_slot.root_slots_one k C K F L E)).
 - rewrite (lin3i09_slots.slots_two k C L E). cbv zeta. eexists. reflexivity.
 - eexists. exact (proj2 (lin3v15_root.root_slots_three k C K F L E)).
Qed.
End lin3w18_pinch.

Module lin3w20_pinch30.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e695_law lin3e221_loop lin3r_rules lin3e699_guard lin3e671_law lin3e83_law
 lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Theorem trail_two n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo -> lin3i08_join.trailOK n.
Proof.
 intros k q Kz Stop Ar.
 destruct (lin3w16_fold.stop_facts n z Kz Stop Ar) as (_ & Room & Cnt & Gt & En & _ & U4 & Lq).
 unfold lin3i08_join.trailOK. cbv zeta. fold k. fold q.
 split;[exact Room|]. split;[exact Cnt|]. split;[exact Ar|]. split;[exact Gt|]. split;[exact En|]. split;[exact U4|]. split;[intros _;exact Lq|].
 pose proof (lin3w11_size.wide_half (lowD k 3) (lin3e504_hist.due k 0) q) as W. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
 pose proof (Nat.Div0.mul_div_le q 2) as Q. unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r.
 revert W Ls Q. generalize (wideMarker (lowD k 3) (lin3e504_hist.due k 0) q) (q/2) (P0K k). clearbody q. clear. intros j h p W Ls Q. nia.
Qed.
End lin3w20_pinch30.

Module lin3w23_pinch1.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e695_law lin3e221_loop lin3r_rules lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e137_cnt.
Local Notation uOne := lin3v16_modes.uOne.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps
 lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma one_count n : lin3v08_fold.uT n<=uOne n<=2+lin3v08_fold.uT n.
Proof.
 unfold uOne,lin3v16_modes.uOne,lin3v08_fold.uT,lin3e705_end.turnsLeft. cbv zeta. generalize (lastTurn (level n)) (cntA (S n) false) (lin3e705_end.leftCount (S n)). intros q c l.
 split.
 - apply Nat.Div0.div_le_mono. lia.
 - pose proof (Nat.Div0.div_mod (c-2*(18+4*q)-l) 2) as A. pose proof (Nat.Div0.div_mod (c-2*(18+4*q+2)-l) 2) as B.
   pose proof (Nat.mod_upper_bound (c-2*(18+4*q)-l) 2). pose proof (Nat.mod_upper_bound (c-2*(18+4*q+2)-l) 2). lia.
Qed.
Lemma one_turns n z : level n=z+7 -> 4<=uOne n.
Proof. intro K. pose proof (lin3v15_turn.turns_four_any n z K). pose proof (one_count n). lia. Qed.
End lin3w23_pinch1.

Module lin3w24_fold.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e695_law lin3e221_loop lin3r_rules lin3e699_pin lin3e699_guard lin3e671_law
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e137_cnt.
Local Notation uFour := lin3v16_four.uFour.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Theorem turns_four36 n z : level n=z+6 -> 4<=uFour n.
Proof.
 intros Kz0. unfold uFour. set (k:=level n) in *. set (q:=lastTurn k) in *. set (m:=S n) in *.
 assert (N:n=z+2) by (unfold k,level in Kz0;lia).
 destruct (lin3v05_front.cnt_closed m) as [C1 _].
 pose proof (lin3v06_coarse.dates_digits6 n z Kz0) as D4. cbv zeta in D4. fold k in D4. fold q in D4.
 pose proof (lin3v06_coarse.level_system6 n z Kz0) as (_ & FZ & _). cbv zeta in FZ.
 replace (m+2) with (S (4+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
 assert (Em:m=z+3) by (unfold m;lia).
 destruct (lin3w11_size.turns_near m q (18+4*q+3)) as (_ & T2).
 - revert C1 D4 FZ Em. generalize (4^(4+z)) (cntA m false). clear. intros. lia.
 - clear. lia.
 - revert C1 D4 FZ Em T2. generalize (4^(4+z)) (cntA m false) (turnsLeft m (18+4*q+3)). clear. intros. lia.
Qed.
Theorem turns_four3 n z : level n=z+7 -> 4<=uFour n.
Proof.
 intros Kz0. unfold uFour. set (k:=level n) in *. set (q:=lastTurn k) in *. set (m:=S n) in *.
 assert (N:n=z+3) by (unfold k,level in Kz0;lia).
 destruct (lin3v05_front.cnt_closed m) as [C1 _].
 pose proof (lin3v06_coarse.dates_digits n z Kz0) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
 pose proof (lin3v06_coarse.level_system n z Kz0) as (_ & FZ & _). cbv zeta in FZ.
 replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
 assert (Em:m=z+4) by (unfold m;lia).
 destruct (lin3w11_size.turns_near m q (18+4*q+3)) as (_ & T2).
 - revert C1 D4 FZ Em. generalize (4^(5+z)) (cntA m false). clear. intros. lia.
 - clear. lia.
 - revert C1 D4 FZ Em T2. generalize (4^(5+z)) (cntA m false) (turnsLeft m (18+4*q+3)). clear. intros. lia.
Qed.
End lin3w24_fold.

Module lin3ex4_pass.
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation uT := lin3v08_fold.uT.
Local Notation FV := lin3f27_link.FV.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition readR n mode (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear (c:Q*tape),tailSite n q rear mode c ->
  exists mid,c -[tm]->+ mid /\
   lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) mid.
Definition sizeP n z (M:Z) (fr:lin3f27_link.front) (qe h:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 fr<>FV /\ 18+4*q<=h<=18+4*q+4 /\
 (PK k+3+u*(PK k+3)<=qe /\ qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20) /\
 (uT n<=u+2 /\ u<=uT n+2) /\
 (u*(PK k+3)+2*q+7<=qe /\ qe<=u*(PK k+3)+2*q+16*(PK k+3)+40) /\
 lin3v14_face.capF n (S z) M.
Lemma sweep_le n : 3<=n -> lin3e456_mar.sweep_size (S n)<=12*PK (level n)+63.
Proof.
 intro N4. pose proof (lin3i18_cap.scale_rel (S n) ltac:(clear - N4;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;clear;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;clear;lia)) in S1.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 unfold lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC. cbv zeta.
 revert S1 EP. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))). clear. intros. lia.
Qed.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
Lemma size_of n z M fr qe x (A B:nat) : let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) (18+4*q+x) in
 x<=3 -> fr<>FV -> qe=A+u*(PK k+3)+2*q+B -> PK k+4<=A -> 7<=A+B ->
 A+B<=lin3e456_mar.sweep_size (S n)+4*PK k+31 -> A+B<=16*PK k+88 -> lin3v14_face.capF n (S z) M -> sizeP n z M fr qe (18+4*q+x).
Proof.
 intros k q u X Nf E A1 A2 A3 A4 Cap. unfold sizeP. cbv zeta. fold k q u.
 destruct (lin3v16_four.turns_any n x X) as (V1 & V2). cbv zeta in V1,V2. fold k q u in V1,V2.
 split;[exact Nf|]. split;[clear - X;lia|]. rewrite E. generalize dependent (u*(PK k+3)). clear - A1 A2 A3 A4 V1 V2 Cap. intros.
 split;[lia|]. split;[lia|]. split;[lia|exact Cap].
Qed.
Lemma cap_pinch n0 z : let n:=S n0 in level n mod 4=2 -> 3<=n -> lin3v14_face.capF n (S z) (mP n).
Proof.
 intros n K4 N4. apply (lin3v05_end.cap_step n (S z) ltac:(clear - N4;lia)). apply lin3v05_step.odd_two.
 replace (n+4) with (level n) by (unfold level;lia). exact K4.
Qed.
Lemma cap_fold n0 z : let n:=S n0 in level n mod 4=3 -> 3<=n -> lin3v14_face.capF n (S z) (mF n).
Proof.
 intros n K4 N4. change (lin3v08_fold.capT n (S z)). apply lin3v08_size.cap_step_two;[clear - N4;lia|].
 apply Nat.even_spec. unfold n,level in K4. exists (2*((S (S (S n0))+2)/4)).
 pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. unfold n. lia.
Qed.
End lin3ex4_pass.

Module lin3w29_pinch.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e41_tow lin3e221_loop lin3r_rules lin3e20_zone lin3e699_guard
 lin3e671_law lin3e223_place lin3e83_law lin3e787_stop lin3e504_hist lin3e716_iter.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma grow_next d r C q : S C<q -> lin3f27_link.rowGrow d r (S C) (S q)<=lin3f27_link.rowGrow d r C (S q)+1.
Proof.
 intro Cq. unfold lin3f27_link.rowGrow.
 replace (S q-S C) with (S (q-S C)) by (clear - Cq;lia).
 replace (S q-C) with (S (S (q-S C))) by (clear - Cq;lia).
 cbn [lin3e716_iter.savedCount].
 replace (S C+(q-S C)) with q by (clear - Cq;lia).
 replace (C+S (q-S C)) with q by (clear - Cq;lia).
 pose proof (Nat.div_mod_eq C 2) as E1. pose proof (Nat.div_mod_eq (S C) 2) as E2.
 pose proof (Nat.mod_upper_bound C 2 ltac:(clear;lia)) as E3. pose proof (Nat.mod_upper_bound (S C) 2 ltac:(clear;lia)) as E4.
 rewrite (Nat.mul_succ_l (S (q-S C))).
 set (w:=S (q-S C)*(dP d+3)). clearbody w. set (j:=wideMarker d r q). clearbody j. set (p:=dP d). clearbody p.
 set (a1:=C/2) in *. set (a2:=S C/2) in *. set (b1:=C mod 2) in *. set (b2:=S C mod 2) in *. clearbody a1 a2 b1 b2.
 clear - E1 E2 E3 E4. lia.
Qed.
End lin3w29_pinch.

Module lin3ex4_root.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e696_last lin3e41_tow lin3e221_loop lin3r_rules
 lin3e20_zone lin3e699_guard lin3e696_law lin3e671_law lin3e223_place lin3e83_law lin3e504_hist lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Section Root.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Big : 2*(8*k+64)<=C.
Lemma K7 : 6<=k. Proof. clear - Kz. lia. Qed.
Lemma void_front : lin3e670_initial.rootEmpty k C -> exists f,lin3i42_link.botG (lin3f27_link.FE,3) (lin3v15_empty.emptySlot k)=(f,3).
Proof. intro Em. destruct (lin3v15_empty.empty_slots k K7 Em ltac:(clear - Big;lia)) as (_ & [(_ & E)|(_ & E)]);eexists;exact E. Qed.
End Root.
End lin3ex4_root.

Module lin3xv5_root.
(* The slots behind an occupied root at C = 1 mod 4 for a contact up to 6 * 4^P (lin3xv5_slot.slot_oneV), where lin3xh1_guard.slots_w goes up to 11/2 *
   4^P. *)
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e668_law lin3e670_initial lin3e695_law lin3e696_last lin3e41_tow lin3e221_loop lin3r_rules
 lin3e20_zone lin3e699_guard lin3e696_law lin3e671_law lin3e223_place lin3e83_law lin3e504_hist lin3e716_iter lin3e35_kap lin3e705_end.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation slots := lin3e720_land.slots.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Transparent lin3e675_zero.fitsRow.
Theorem slots_v k :
 let C:=rootDate k in 6<=k -> 12<=C -> C mod 4=1 -> (lin3x05_guard.contact k<=6*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3).
Proof.
 intros C K L M X. pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 assert (XE:(lin3e505_pay.exitPay k C (markerAt 2 C)<=6*4^Z.of_nat (upperP k))%Z).
 { unfold lin3h15_e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 exact (lin3xv5_slot.slot_oneV k C K F L M XE).
Qed.
End lin3xv5_root.
