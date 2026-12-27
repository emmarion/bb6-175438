(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e20_to_ex5_tie
 e227_to_e335_child e232_to_e493_land e246_to_h10_exit e250_to_xs8_lpass e259_to_i38_budget e318_to_e675_turn e33_to_e115_p10 e343_to_e695_law
 e395_to_e761_measure e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e56_to_e57_ev
 e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_h22_four e702_to_xs8_enter e714_to_x04_gap e715_to_v19_ctwo
 e725_space_to_space e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e774_to_xf2_cut e786_to_v10_fold
 e82_to_e456_cap e83_to_e89_tokj ex4_to_xf1_pass ex4_to_xv5_root f14_to_v07_marg f17_to_h93_rows i02_to_v14_face i03_to_zf0_contact i04_to_v06_grow
 i05_to_w59_pinchs i12_to_w12_guards i47_to_v14_pinchs v04_band_to_bsite v08_to_xs8_ladmarg v14_to_v15_turn v15_to_x01_empty v16_foldg_to_modes
 v16_to_xt6_lser v18_to_w43_level v20_to_xm9_room v21_cthree_to_cthree w14_to_xf5_mark w22_to_xh1_guard w26_to_xt4_ohead w27_to_xt0_tall
 w41_rise_to_tail w41_to_xt7_root w60_to_xp0_stop xd9_to_xv3_route xe0_to_xw6b_land xi2_to_xt2_prod xm8_to_xu6_exit xs8_bal_to_tail.
From L3 Require lin3xd9_tail lin3xf5_scan lin3ya0_z_xq9_fold.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation StopOK := lin3xs4_stop.StopOK.

Module lin3xs4_more.
(* The stop passes beyond the basic ones of lin3ex4_pass, each for any rear, in the form StopOK. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep lin3xd9_tail lin3e787_visit
 lin3e368_origin lin3e787_site lin3e705_gate.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation selected := lin3e787_site.selected.
Local Notation uT := lin3v08_fold.uT.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem ok_one n z M fr qe h : onePass n M fr qe -> sizeP n z M fr qe h -> StopOK n z (S (lastTurn (level n))).
Proof. intros P Sz. exists M,fr,qe,h. split;[left;split;[reflexivity|exact P]|exact Sz]. Qed.

Theorem late_pass n z : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=3 -> (64<=lin3e83_law.pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xe0_site.lateBand k q ->
 lin3v14_cross.qeCrossF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k) ->
 onePass n (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v14_cross.qeCrossF n).
Proof.
 intros k q Kz K4 P64 Stop Band Lim. assert (K:6<=k) by (clear - Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3xe0_pass.late_turns n z Kz) as U4. cbv zeta in U4. fold k q in U4.
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 pose proof (lin3i09_gate.gates_last k K) as Gt. pose proof (lin3i09_gate.enables_two k K Stop) as En.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & Tgs). cbv zeta in Len.
 assert (Rd:forall rear (c1:Q*tape),lin3xe0_site.lateSite n q rear c1 -> exists mid,c1 -[tm]->+ mid /\
   lin3i03_meter.metAt (lin3e395_band.initial_width (S n) (Fb1R (S n))) (S n) (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE (lin3v14_cross.qeCrossF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) mid).
 { intros rear c1 Ts. unfold lin3v14_cross.qeCrossF in Lim|-*. cbv zeta in Lim|-*. fold k q in Lim|-*.
   pose proof (lin3xe0_read.late_site_reading n q rear c1) as Lr. cbv zeta in Lr. fold k in Lr.
   destruct (Lr K4 K Room Cnt Gt En Band U4 Tgs) as (mid & qq & Run & Sz & At);[|intro E;rewrite E in Len;cbn [length] in Len;clear - Len Lq;lia|exact Ts|].
   { rewrite Len. clear - Lim. lia. }
   rewrite Len in Sz.
   exists mid. split;[exact Run|].
   match goal with |- context[lin3h97_link.frontS _ _ _ ?a] => replace a with qq by (clear - Sz;lia) end. exact At. }
 unfold lin3xs4_stop.onePass. cbv zeta. intros rear c (Test & Site). fold k q in Test,Site|-*. rewrite Stop in Test,Site.
   destruct (lin3xe0_site.tail_two_late n q _ c K Room Test Band Site) as (c1 & R0 & Ts).
   destruct (Rd _ c1 Ts) as (mid & Run & At). exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.

Theorem late_stop_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 0<=z -> k mod 4=3 -> (64<=lin3e83_law.pK k)%Z -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3xe0_site.lateBand k q ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M3 P64 Stop Band. assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v14_cross.qeCrossF n) (18+4*q+1)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 1 (2*PK k+7) 7);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra;cbv zeta;rewrite ?Nat.add_1_r;fold k q;clear;lia. }
 do 4 eexists. split;[|exact Sz]. apply (late_pass n z Kz M3 P64 Stop Band).
 destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))).
Qed.

Lemma one_siteO n rear c : let k:=level n in let q:=lastTurn k in 6<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne ->
 siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossOne dst.
Proof.
 intros k q K Stop (Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xp1_site.tail_one_any n q _ c (lin3e700_space.room_to_cross n K) Test Site).
Qed.

Lemma three_siteO n rear c : let k:=level n in let q:=lastTurn k in 6<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> lin3xp0_site.threeRoom n q ->
 siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossThree dst.
Proof.
 intros k q K Stop Rm (Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3xp0_site.tail_three_strip n q _ c (lin3e700_space.room_to_cross n K) Test Rm Site).
Qed.

Section Lift.
(* marker 0 gone there: the visit count is S q *)
Import lin3e41_tow lin3e570_row lin3e594_prefix lin3e663_drift lin3e664_solid lin3e664_prefix lin3e672_lean lin3e675_zero lin3e716_rear lin3e716_turn
 lin3e525_plan lin3e669_origin lin3e695_base lin3e787_pair lin3e37_lean lin3e137_cnt lin3e96_ind lin3f01_trail lin3e710_exact lin3w41_band
 lin3w41_tail.
End Lift.
Theorem strip_stop n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> k mod 4=2 -> lin3xp0_stop.threeWideP k ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M2 (St & Ed). fold q in St,Ed. assert (K:6<=k) by (clear - Kz;lia). assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw.
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 pose proof (lin3ex4_pass.cap_pinch n0 z M2 N4) as Cap. fold n in Cap.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v21_cthree.qeTL n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (lin3e456_mar.sweep_size (S n)+3*PK k+9) 8);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3v21_cthree.qeTL;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);try (clear;unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC;lia);clear - Sw;lia. }
 assert (Rm:lin3v21_cthree.qeTL n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 pose proof (lin3xp0_read.lean_strip n K St Ed) as Lb.
 assert (Rd:lin3ex4_pass.readR n lin3e787_stop.CrossThree (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3v21_cthree.qeTL n)).
 { unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
   exact (lin3xp0_read.three_reading_strip n rear c M2 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts). }
 pose proof (proj1 Lb) as Rg.
 do 4 eexists. split;[|exact Sz]. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
   destruct (three_siteO n rear c K St Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem fold_strip_stop n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> k mod 4=3 -> lin3xp0_stop.threeWideP k ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 M3 (St & Ed). fold q in St,Ed. assert (K:6<=k) by (clear - Kz;lia). assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2.
 pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xn0_fold.qeTLF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) 8);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3xn0_fold.qeTLF;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (uT n);clear;lia. }
 assert (Rm:lin3xn0_fold.qeTLF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 pose proof (lin3xp0_read.lean_strip n K St Ed) as Lb.
 assert (Rd:lin3ex4_pass.readR n lin3e787_stop.CrossThree (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xn0_fold.qeTLF n)).
 { unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
   exact (lin3ya0_z_xq9_fold.three_reading_fold_strip n rear c M3 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts). }
 pose proof (proj1 Lb) as Rg.
 do 4 eexists. split;[|exact Sz]. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
   destruct (three_siteO n rear c K St Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
   exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem switch_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> chooseStop k q=MergeFour -> lin3w59_read.switchBand k q -> lin3w59_word.collideAt n q ->
 Nat.even (turnsLeft (S n) (lin3e705_gate.tailPairs q))=false ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 P64 K4 Stop Band Coll Ue. assert (K:6<=k) by (clear - Kz;lia). assert (N4:3<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3w60_step.switch_room n z Kz) as Rm. cbv zeta in Rm. fold k q in Rm.
 pose proof (lin3w60_step.uS_four n z Kz) as U4. unfold lin3w60_step.uS in U4. fold k q in U4.
 exists (lin3i08_pass.startMeter (S n) (Fb1R (S n))),lin3f27_link.FE,(lin3w59_read.qeSw n),(20+4*q).
 split.
 - unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site. fold k q. pose proof Site as (Test & Sel). fold k q in Test,Sel. rewrite Stop in Test,Sel. cbn [selected] in Sel.
   exact (lin3xg0_pass.switch_rear n _ c K4 K Stop Band U4 Ue Lq Rm Coll Test Sel).
 - pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw. pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3w60_step.uS in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. change (turnsLeft (S n) (20+4*q)) with (turnsLeft (S n) (20+4*lastTurn (level n))).
   replace (turnsLeft (S n) (20+4*lastTurn (level n))) with (lin3v08_fold.uT n) by (unfold lin3v08_fold.uT;f_equal;lia).
   assert (Eq:lin3w59_read.qeSw n=lin3e456_mar.sweep_size (S n)+5*PK k+15+turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)+(3+2*(q+2))) by reflexivity.
   rewrite Eq,Eu,Nat.mul_add_distr_r. generalize dependent (turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)). generalize dependent (lin3e456_mar.sweep_size (S n)). clearbody q.
   split;[discriminate|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. exact (lin3ex4_pass.cap_pinch n0 z K4 N4).
Qed.
End lin3xs4_more.

Module lin3xs8_gpass.
(* The full MergeFour stop when marker 0 of the root row is gone at the date S q: the metered reading (read_full_gone). *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e700_space lin3e712_rest lin3e93_sweep lin3e37_lean lin3e137_cnt lin3e96_ind
 lin3e91_chain lin3f01_trail lin3xs8_full lin3xs8_band lin3xs8_enter lin3xs8_epass lin3xs8_fee.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.
Local Notation capOf := lin3xe9_pass.capOf.
Local Notation qeLift := lin3xe9_pass.qeLift.
Local Notation full_entered := lin3xs8_epass.full_entered.
Local Notation last_rows := lin3xe9_pass.last_rows.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Section Zero.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis P64 : (64<=pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Hypothesis W : lin3xs8_band.fullFour k q.
Hypothesis Ap : (lin3e9_unit.AP P<lin3e573_order.valueAt d r (S q) 0)%Z.
Hypothesis Cq : C<q.
Hypothesis Big : 2*(8*k+64)<=C.
Local Notation qeZero := lin3xe9_pass.qeZero.
Lemma K7z : 6<=k. Proof. clear - Kz. lia. Qed.
Theorem read_full_gone T B (src:Q*tape) : (L6K k<=externalGap k q)%N -> wideMarker d r (S q)=0 ->
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q) T src -> T=lin3e716_rear.putRear d r (S q) (wideMarker d r q) B ->
 exists mid,src -[tm]->+ mid /\ lin3i03_meter.metAt (capOf n) (S n) (lin3h97_link.frontS 9 P lin3f27_link.FE (qeZero n+wideMarker d r q)) (den B) mid.
Proof.
 intros Pay J0 At ->. pose proof K7z as K.
 pose proof (lin3x01_last.wide_turns n z Kz) as [U _].
 destruct (full_entered n _ src Rt K W (lin3w01_gen.trail_count n z Kz) ltac:(pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as F5;change (4^5) with 1024 in F5;unfold lin3v16_mfour.uWide in *;clear - U F5;lia) Pay At)
   as (mid & b & c & Run & Q64 & En).
 pose proof (lin3xf5_mark.last_two k K P64 ltac:(clear - Cq Big;lia)) as Lq1.
 destruct (last_rows k K Cq) as (_ & _ & _ & _ & _ & Di).
 destruct (lin3h95_scale.root_lean d r k C K eq_refl eq_refl eq_refl (lin3i49_form.plain_root k K) (proj2 (lin3e669_origin.bottom_ready k K)) Big) as (Cl & _ & Mid0 & Lean0).
 pose proof (lin3xs8_fee.fee_cap6 k K P64 ltac:(destruct W as [W1 _];clear - W1;lia)) as Fc.
 pose proof (lin3w23_marker.last_marker k K P64) as Lq.
 pose proof (lin3i08_join.root_scale k) as Ed.
 pose proof (lin3i49_form.plain_root k K) as Pr.
 destruct (lin3xe9_pass.size_zero n0 z Kz Z1 Rt) as (_ & Hh & (W1 & W2) & _).
 pose proof (proj2 (proj2 (proj2 (lin3w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))) as Lim. unfold qeZero in Lim.
 assert (P128:128<=P).
 { pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as B1. change (128<=Pnx (PK k)). unfold Pnx,PK. clear - B1. lia. }
 assert (Fee:(lin3e227_upper.tollL (lin3e41_tow.dP d)<=lin3e573_order.valueAt d r (S q) 0)%Z -> lin3e717_paid.endBounds (lin3e41_tow.dP d) (qeLift n+lin3e41_tow.dP d+1) (Z.to_N (lin3e573_order.valueAt d r (S q) 0-lin3e227_upper.tollL (lin3e41_tow.dP d)))).
 { intro Toll0. apply (lin3x92_scan.zero_fee d r C (S q) _ Pr Cl ltac:(clear - Cq;lia) ltac:(clear;lia));[rewrite Ed;clear - Lim;lia|exact J0|exact Toll0|rewrite Ed;exact Fc]. }
 unfold lin3i44_pass.enteredM in En.
 enough (St:exists dst,mid -[tm]->* dst /\ lin3i03_meter.metAt (capOf n) (S n) (lin3h97_link.frontS 9 P lin3f27_link.FE (qeZero n+wideMarker d r q)) (den B) dst)
  by (destruct St as (dst & Go & Fin);exists dst;split;[exact (progress_evstep_trans _ _ _ _ Run Go)|exact Fin]).
 refine (lin3i03_meter.met_step _ _ _ _ _ (den B) mid _ En).
 intros s E. change (upperP (S (S n)+2)) with P in E.
 assert (F0:lin3e727_six.funding 9 b (lin3e41_tow.dP d) (qeLift n) c s) by (rewrite Ed;destruct b;exact E).
 destruct (lin3xf5_scan.gone_zero d r C 9 b (S q) (wideMarker d r q) (qeLift n) c s ltac:(clear;lia) ltac:(rewrite Ed;exact P128) (lin3e695_base.root_lined k K) Mid0 Lean0 ltac:(clear - Cq;lia) J0 Lq1
   (lin3e725_tag.emitted_tags d r q Pr) Di Q64 ltac:(rewrite Ed;clear - Lim;lia) ltac:(rewrite Ed;exact Ap) Fee F0) as (o & l & e & Run0 & M0 & D0).
 exists o,l,e. split;[exact Run0|]. split;[|exact (D0 B)].
 rewrite Ed in M0. unfold qeZero. exact M0.
Qed.
End Zero.
End lin3xs8_gpass.

Module lin3xs8_stop.
(* The full MergeFour stop as a part of a level step (StopOK). *)
(* For crossing ratio 75/11 < R <= 160, at both visit counts. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep lin3xd9_tail lin3e787_visit
 lin3e368_origin lin3e787_site lin3e705_gate.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Section Full.
Import lin3xs8_full lin3xs8_band lin3xs8_tail lin3xs4_more lin3e41_tow lin3e570_row lin3e594_prefix lin3e663_drift lin3e664_solid lin3e664_prefix
 lin3e672_lean lin3e675_zero lin3e716_rear lin3e716_turn lin3e525_plan lin3e669_origin lin3e695_base lin3e787_pair lin3e37_lean lin3e137_cnt
 lin3e96_ind lin3f01_trail lin3e710_exact.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.
Theorem full_siteR n rear c :
 let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 6<=k -> fullFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 siteR n rear c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 exists dst,c -[tm]->+ dst /\ (L6K k<=externalGap k q)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q)
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) h rear)) dst.
Proof.
 intros k q d r h K H Count (_ & Sel) In Test M Fit Force Digit.
 fold k q in Sel. rewrite (full_stop k q H) in Sel.
 change (pairSite n q rear MergeFour c) in Sel.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 fold d r in V,Rap. fold d in L.
  assert (Old:kept d r (S q) h rear [(passGaps d r (S q) h,None,None)] rear).
 { split;[exact In|]. reflexivity. }
 destruct (turn_kept d r (S q) h rear _ rear V Rap L Test Old M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 change (walks (dP d) (rowIn d r (S q)) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 assert (E0:den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) pre Y).
 { unfold denZ. change (upperP k) with (dP d). rewrite <-Eq. reflexivity. }
 destruct (site_full_tail n q rear c pre post Y T1 Room (chooses_full k q K H) Count Sel E0 Act)
   as (dst & Run & Pay & End).
 exists dst. split;[exact Run|]. split;[exact Pay|].
 assert (Out':runsZ (upperP (level n)) post T1=
   trailRuns (previousGaps (level n) (S (lastTurn (level n)))) (putRear d r (S q) h rear)) by exact Out.
 cbv zeta in End. rewrite Out' in End. exact End.
Qed.

Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Hypothesis W : lin3xs8_band.fullFour k q.
Hypothesis Cq : C<q.
(* marker 0 of the root row still there at the date S q: the visit count is S (S q) *)

(* marker 0 gone there: the visit count is S q *)
Import lin3xs8_lpass lin3xs8_gpass.
Theorem ok_full : 0<wideMarker d r (S q) -> StopOK n z (S (S q)).
Proof.
 intro J0. assert (K:6<=k) by (clear - Kz;lia). pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 destruct (lin3xe9_pass.last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 exists (lin3xe9_pass.capOf n),(lin3xf1_pass.frLift n),(lin3xe9_pass.qeLift n),(18+4*q+4). split;[|exact (lin3xf1_pass.size_lift n0 z Kz Z1 Rt)].
 right. split;[reflexivity|]. split;[exact J0|]. unfold lin3xs4_stop.twoPass. cbv zeta. intros rear c Site.
 destruct (full_siteR n rear c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At).
 destruct (lin3xs8_lpass.read_full n0 z Kz Z1 Rt W J0 _ m1 Pay At) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
Theorem ok_full_gone : 2*(8*k+64)<=C -> (lin3e9_unit.AP (upperP k)<lin3e573_order.valueAt d r (S q) 0)%Z -> StopOK n z (S q).
Proof.
 intros Big Ap. assert (K:6<=k) by (clear - Kz;lia). pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 assert (J0:wideMarker d r (S q)=0) by (apply lin3x92_cap.marker_gone;rewrite (lin3i08_join.root_scale k);exact Ap).
 destruct (lin3xe9_pass.last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & _). cbv zeta in Len. rewrite J0 in Len.
 assert (Em:previousGaps k (S q)=[]) by (destruct (previousGaps k (S q));[reflexivity|cbn in Len;clear - Len;lia]).
 refine (ok_one n z (lin3xe9_pass.capOf n) lin3f27_link.FE (lin3xe9_pass.qeZero n) (18+4*q) _ (lin3xe9_pass.size_zero n0 z Kz Z1 Rt)).
 unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (full_siteR n rear c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At). rewrite Em in At.
 destruct (lin3xs8_gpass.read_full_gone n0 z Kz Z1 P64 Rt W Ap Cq Big _ _ m1 Pay J0 At eq_refl) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
End Full.
End lin3xs8_stop.
