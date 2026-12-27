(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e707_train e110_to_h08_path e111_to_e612_bound e131_to_f44_vnil e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e232_to_e493_land e259_to_i38_budget e30_to_e40_chk
 e33_to_e115_p10 e343_to_e695_law e395_to_e761_measure e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass
 e477_to_f03_head e491_to_e706_join e499_to_e512_hit e56_to_e57_ev e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e687_to_x04_spent
 e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e72_to_e76_stop e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band
 e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step ex1_to_ya1_cond ex4_to_xf1_pass
 ex4_to_xt6_kid ex4_to_xv5_root ex7_to_xu3_back exv_to_exv_rows f02_to_zq_fold f11_to_f80_f12_child f14_to_v07_marg f15_to_w59_price f17_to_h93_rows
 f29_to_v23_size f55_to_w32_cstop i02_to_v14_face i04_to_v06_grow i05_to_w59_pinchs i12_to_w12_guards i47_to_v14_pinchs v04_band_to_bsite
 v14_to_v15_turn v15_to_x01_empty v16_foldg_to_modes v16_to_xt6_lser v18_to_w43_level v19_to_w37_seed v20_to_xm9_room v21_cthree_to_cthree
 v23_to_x04_dec w12_to_w14_rootg w14_to_w14_head w14_to_x04_exits w14_to_xf5_mark w14_to_y03_kid w22_to_xh1_guard w24_to_xs9_two w26_to_xt4_ohead
 w41_to_xt3_two w41_to_xt7_root w60_to_xp0_stop x04_to_zg_exit xd9_to_xv3_route xp0_to_xt6_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3x48_gstop.
Import lin3e257_measured lin3e259_index lin3e221_loop lin3b2_rle lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap
 lin3e699_guard lin3e706_single lin3e706_join lin3e112_join lin3e714_reserve lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3e707_token
 lin3e786_fields lin3e715_saved lin3e38_lvl lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3f17_row lin3e93_sweep
 lin3e20_zone lin3e786_switch lin3e695_law lin3e705_end lin3e659_bound lin3e716_iter lin3e653_start lin3f40_pay lin3f27_link lin3v19_hbot lin3x04_pass
 lin3w14_stop.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps rootBottom rearAfter
 lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt
 lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Definition tdT := list run -> nat -> nat -> nat -> N -> list run -> Prop.
Definition trailExitG n (TD:tdT) (hh cb:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear h a t g R Fb,
  TD rear h a t g R -> (L6K k<=g)%N ->
  h=hh /\ exists e w c x obj len,
   lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ exitAt x 18 (p4 (upperP k)) w c e /\ (c=3 \/ x=XK /\ c=5) /\
   turnsLeft (S n) h*(PK k+3)+cb+1<=w<=turnsLeft (S n) h*(PK k+3)+cb+2+P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
    =obj (den (trailRuns (previousGaps k q) rear) 0inf).
Definition childStopTG n (TD:tdT) (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 forall U h a t g R Fb,
  TD (lastRear k U) h a t g R -> (L6K k<=g)%N ->
  h=hh /\ C<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\
   (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) /\
   turnsLeft m' h*(PK k+3)+S (q-C)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-C)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (rootBottom k U) 0inf).
Theorem stopT_of_exitG n (TD:tdT) hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k (lin3e671_law.rootDate k) ->
 trailExitG n TD hh cb -> 4<=turnsLeft (S n) hh ->
 childStopTG n TD hh cb.
Proof.
 intros k q K7 C0 Lm First Ex U4 U h a t g R Fb TD0 Pay. destruct (Ex _ h a t g R Fb TD0 Pay) as (-> & e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 split;[reflexivity|]. exact (exit_tight n U hh cb _ o1 l1 e0 w c x _ K7 C0 Lm First U4 Run Mg Cc Sz I).
Qed.
Local Transparent secondOut.
End lin3x48_gstop.

Module lin3xs4_two.
(* The child's CrossTwo stop over an occupied root (occ_stop_two). *)
Import lin3e41_tow lin3e221_loop lin3b2_rle lin3e9_unit lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place
 lin3e35_kap lin3e700_space lin3e787_stop lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard
 lin3e112_join lin3f11_walk lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3f11_child lin3f16_older
 lin3f17_row lin3f19_count lin3e715_saved.
Local Open Scope nat_scope.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e787_seed.seedAt previousGaps lastTurn lin3e671_law.rootDate
 wideMarker.
Theorem occ_stop_two n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo -> 4<=turnsLeft (S n) (19+4*q) ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3e671_law.rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.childStopO n CrossTwo (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4 Lm Odd XA Gap U h a t g R Fb TD Pay. destruct (lin3x05_child.occ_sweep k K7 Lm Odd XA Gap) as (Lt & Mb & Sw).
 exact (lin3zg_exit.two_walk n _ _ _ _ _ K7 K4 (Nat.lt_le_incl _ _ Lt) Mb (lin3zg_exit.sweep_walk k q _ _ _ K7 (Nat.le_succ_diag_r _) (Nat.lt_le_incl _ _ Lt) Sw) h a t g R Fb Stop Ar U4 TD Pay).
Qed.
End lin3xs4_two.

Module lin3ya0_z_w48_c_w44_tight.
(* A CrossFour stop of the child, at a root with its first marker (child_stopT_four). *)
Import lin3e257_measured lin3e259_index lin3e221_loop lin3r_rules lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e699_guard
 lin3e709_walk lin3f01_site lin3f11_walk lin3e787_visit lin3e504_hist lin3e714_train lin3e707_token lin3f11_child lin3e696_law lin3e715_saved
 lin3f19_count lin3e437_six lin3e554_source lin3e668_law lin3f16_older lin3e20_zone lin3e756_wide lin3e786_switch lin3e786_test lin3e695_law
 lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end lin3e659_bound lin3e729_caller lin3e653_start lin3f27_link lin3x04_site lin3w14_stop.
Section WidthS.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2 rootDate initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K
 lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Theorem child_stopT_four n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k (lin3e671_law.rootDate k) ->
 childStopT n CrossFour (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Stop Ar Lm First. unfold childStopT. cbv zeta. fold k q.
 intros U h a t g R Fb TD Pay.
 assert (Eh:h=21+4*q).
 { pose proof TD as (_ & s0 & m0 & _ & Rest). cbv zeta in Rest. destruct Rest as (Hh & _). lia. }
 subst h. split;[reflexivity|].
 destruct (four_series n q (lastRear k U) (21+4*q) a t g R (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) (lin3f19_count.rows_count n K7) Stop Ar TD Pay)
   as (_ & T1 & Sm).
 destruct (lin3f80_f16_older.child_before_rows n U (21+4*q) a t g R Fb K7 K4 (lin3f19_count.rows_count n K7) Stop Ar TD Pay)
   as (e0 & w & o1 & l1 & Run & Mg & Sz & Oc & I).
 fold k q in Run,Mg,Sz,Oc,I,Sm.
 set (uu:=turnsLeft (S n) (21+4*q)) in *. set (P:=upperP k) in *. set (C:=lin3e671_law.rootDate k) in *.
 set (b:=lastSide false uu) in *.
 pose proof (count_small n) as Cs. fold k in Cs.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 assert (OM:1<=offM false uu<=2) by (unfold offM;destruct (Nat.even uu);lia).
 assert (U1:uu<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-C)<=P0K k+1) by lia.
 destruct (lin3e715_saved.saved_gaps k q (PeanoNat.Nat.lt_le_incl _ _ K7)) as (Len & _). cbv zeta in Len. rewrite Len in Sz,Oc.
 assert (Mb0:markerAt 2 C<=P0K k).
 { exact (proj1 (proj2 (lin3w14_rewind.root_sweep k K7 Lm First))). }
 set (L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) in *.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;clear;lia).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 destruct (root_walk_19 k U true w e0 K7 Lm First
   ltac:(clear -Sz EK Big;destruct b;lia)
   ltac:(fold P q C L;rewrite EL;clear -Sz M1 M2 Mb0 Oc Q2 Ls EK U2 OM;destruct b;lia) Mg)
   as (Cq & Mb & _ & o3 & l3 & e & y & Path & End & Y & I3).
 fold P C q L in End,Y,Cq.
 split;[exact Cq|].
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
 split;[exact End|].
 split;[clear -Y Sz T1 OM;destruct b;lia|].
 split;[clear -Y Sz U2 Mb0 OM;destruct b;lia|].
 rewrite I,I3. reflexivity.
Qed.
End WidthS.
End lin3ya0_z_w48_c_w44_tight.

Module lin3ya0_z_ex4_kid.
(* What a child's root stop gives: from the stop's mode and its predicate stopP to the site law of the child (stop_mode, stopX). *)
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid.
Section WidthS.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Theorem stop_mode n z s mode : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopM s=Some mode -> stopP k s ->
 lin3x04_site.siteLaw n mode /\ (rootCase k (rootDate k) -> seedGap k -> lin3v19_hbot.childStopH n mode (hhOf s q) (cbOf s (PK k))) /\
 (rootFirst k (rootDate k) -> lin3w14_stop.childStopT n mode (hhOf s q) (cbOf s (PK k))).
Proof.
 intros k q Ek K4 Pk Em SP. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm.
 pose proof (fun hh H=>lin3x04_stop.turns_any n z hh Ek H) as U4. cbv zeta in U4. fold k q in U4.
 pose proof (U4 (19+4*q) ltac:(clear;lia)) as U19. pose proof (U4 (20+4*q) ltac:(clear;lia)) as U20. clear U4.
 pose proof (proj2 (proj1 (size_ok k s K))) as Cb.
 destruct s;try discriminate Em;injection Em as <-;cbn [stopP] in SP;cbv zeta in SP;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in *.
 - destruct SP as (Cs & Ta). split;[exact (lin3x04_site.site_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   split;[intros RC Sg;exact (lin3v19_hbot.child_stop_two n K K4 Cs Ta U19 RC Sg)|].
   intro Fi. exact (lin3w14_stop.child_stopT_two n K K4 Cs Ta U19 Fi).
 - destruct SP as (Cs & Ta). split;[exact (lin3x04_site.site_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   split;[intros RC Sg;exact (lin3w32_cstop.child_stop_three n z Ek K4 Cs Ta Lm RC Sg)|].
   intro Fi. exact (lin3w14_stop.stopT_of_exit n _ _ _ K Cb Lm Fi (lin3w32_cthree.three_exit n K K4 Cs Ta U20) U20).
 - destruct SP as (Cs & Ta). split;[exact (lin3x04_site.site_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   split;[intros RC Sg;exact (lin3v19_hbot.child_stop_fourH n K K4 Cs Ta RC Sg)|].
   intro Fi. exact (lin3ya0_z_w48_c_w44_tight.child_stopT_four n K K4 Cs Ta Lm Fi).
 - pose proof (proj1 SP) as B. split;[exact (lin3x04_site.site_law_merge n K K4 B)|].
   split;[intros RC Sg;exact (lin3x04_stop.child_stop_merge n z Ek K4 B RC Sg)|].
   intro Fi. exact (lin3w14_stop.stopT_of_exit n _ _ _ K Cb Lm Fi (lin3x04_exits.merge_exit n K K4 B U20) U20).
Qed.
Theorem stopX n z s mode : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopM s=Some mode -> stopP k s -> rootCase k (rootDate k) -> seedGap k ->
 exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk Em SP RC Sg. destruct (stop_mode n z s mode Ek K4 Pk Em SP) as (Law & Stop & _).
 exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) mode).
 split;[exact Law|exact (lin3w37_stop.stop_of_mode n mode _ _ (Stop RC Sg))].
Qed.
End WidthS.
End lin3ya0_z_ex4_kid.

Module lin3ya0_z_xj5_kid.
(* A child's root stop at an odd root date, with the root contact at most AP (stop_high). *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3e35_kap lin3e83_law lin3e257_measured lin3e699_guard lin3y03_num lin3w48_fast
 lin3ex4_kid lin3ya0_z_ex4_kid.
Section WidthS.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Theorem stop_high n z s mode : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopM s=Some mode -> stopP k s -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (dP (lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n mode /\ lin3x05_child.childStopO n mode (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk Em SP Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm.
 pose proof (lin3x04_stop.turns_any n z (19+4*q) Ek ltac:(clear;fold k q;lia)) as U19. pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20.
 pose proof (proj2 (proj1 (size_ok k s K))) as Cb.
 destruct s;try discriminate Em;injection Em as <-;cbn [stopP] in SP;cbv zeta in SP;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in *.
 - destruct SP as (Cs & Ta). split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3xs4_two.occ_stop_two n K K4 Cs Ta U19 Lm Odd Ca Og).
 - destruct SP as (Cs & Ta). split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og (lin3w32_cthree.three_exit n K K4 Cs Ta U20) U20).
 - destruct SP as (Cs & Ta). split;[exact (lin3x05_law.occ_law_guard n _ K K4 Cs (guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3x05_stopf.occ_stop_four n K K4 Cs Ta Lm Odd Ca Og).
 - pose proof (proj1 SP) as B. split;[exact (occ_law_merge n K K4 B)|].
   exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og (lin3x04_exits.merge_exit n K K4 B U20) U20).
Qed.

End WidthS.
End lin3ya0_z_xj5_kid.

Module lin3xs9_kid.
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation FE := lin3f27_link.FE.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
(* The child level over a first root as a product of stop, root and rows, for every level. *)
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation childHeadX := lin3w37_chain.childHeadX.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Definition sizesK n hh cb : Prop := 33<=cb<=4*PK (level n)+9 /\ 8*lastTurn (level n)+36<=2*hh<=8*lastTurn (level n)+42.

Local Notation MG n := (21+botMg (vK (level n)))%Z.
Local Notation FR n := (botFront FE (vK (level n))).
Section Heads.
Variables (n z:nat).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
(* row two in either form: ends0 (something saved) or endsP (nothing asked) *)
Definition rowTwo : Prop := lin3w07_pair.secondEnds0 n \/ lin3w24_tight.secondEndsP n.
Lemma second_of f : rowTwo -> lin3v23_head.childSecondF n f (MG n) (FR n).
Proof. intros [E|E];[exact (lin3v23_head.child_second_anyF n z f Kz E)|exact (lin3w24_tight.child_second_tight n z f Kz E)]. Qed.
End Heads.

Section WidthS.
Local Notation stopAny := lin3xs9_part.stopAny.
Definition StopAny n hh cb : Prop := sizesK n hh cb /\ exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ stopAny n TD hh cb.
Definition HeadAny n la lb mg fr : Prop := forall (TD:tailRel) hh cb,sizesK n hh cb -> stopAny n TD hh cb ->
 exists rc,rc<=3*upperP (level n)+9 /\ childHeadX la lb n TD hh rc cb mg fr.
Theorem stop_first n z s mode : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> lin3ex4_kid.stopM s=Some mode -> stopP k s -> rootFirst k (rootDate k) -> StopAny n (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk Em SP Fi. split;[exact (lin3ex4_kid.size_ok k s ltac:(clear -Ek;lia))|].
 destruct (lin3ya0_z_ex4_kid.stop_mode n z s mode Ek K4 Pk Em SP) as (Law & _ & StopT).
 eexists. split;[exact Law|exact (lin3xs9_part.stop_of_T n mode _ _ (StopT Fi))].
Qed.
End WidthS.
End lin3xs9_kid.

Module lin3xt6_reg.
(* The regular routes together.  RegRoute n RT M: the route's pass is a run of the machine with meter M, head digit 1, residue bound 8 (pinch: startMeter, fold: initial_width).
   reg_pinch and reg_fold are the two instances. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep lin3xt6_core lin3xt6_route.
Local Open Scope nat_scope.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Record RegRoute n (RT:Route false n) (M:N->Z) : Prop := mkReg {
 rg_r : rt_r RT=8%Z; rg_x : rt_x RT=1;
 rg_land : forall Fb h a t g R Q Rr,rt_land RT Fb h a t g R Q Rr -> metLand false n M Fb h a t g R Q Rr }.
Lemma reg_pinch n Ev Two : RegRoute n (route_odd n Ev Two) (wP n).
Proof. split;[reflexivity|reflexivity|intros;assumption]. Qed.
Lemma reg_fold n Ev One : RegRoute n (route_even false n Ev One) (wF n).
Proof. split;[reflexivity|reflexivity|intros;assumption]. Qed.
End lin3xt6_reg.
