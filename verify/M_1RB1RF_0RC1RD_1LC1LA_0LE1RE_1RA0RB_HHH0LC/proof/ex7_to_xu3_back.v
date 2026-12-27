(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low
 e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e213_to_e221_partial e229_to_e549_four e232_to_e493_land e239_to_e506_start e259_to_i38_budget
 e289_to_f80_f31_ten e309_factors_to_numbers e30_to_e40_chk e318_to_e675_turn e33_to_e115_p10 e343_to_e695_law e38_to_e579_speed e38_to_e772_index
 e39_to_e365_tight e39_to_w08_pow e426_to_f44_endv e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head
 e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e687_to_x04_spent e708_to_x04_series
 e714_to_x04_gap e715_to_v19_ctwo e734_to_x03_tape e736_to_x05_slot e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e775_law_to_law
 e775_to_xu2_fall e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e93_to_e612_life ex1_to_ya1_cond ex7_to_ex7_pow exi_to_exk_root
 exk_to_xt9_core f02_to_zq_fold f11_to_f80_f12_child f14_to_v07_marg f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop f78_to_f81_top i04_to_w08_occ
 i12_to_w12_guards i24_to_x05_three v18_to_w43_level v19_to_w37_seed w12_to_w14_rootg w14_to_w14_head w14_to_x04_exits w22_to_xh1_guard x04_to_zg_exit
 x11_to_xx1_num xd0_to_zg_restnum.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x05_child.
Import lin3e257_measured lin3e669_origin lin3e259_index lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e9_unit lin3e671_law lin3e37_lean
 lin3e108_l1s lin3e223_place lin3e35_kap lin3e91_chain lin3e699_guard lin3e706_single lin3e706_join lin3e107_cfold lin3f01_site lin3e112_join
 lin3f10_guard lin3e714_reserve lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3e715_saved lin3e38_lvl lin3e437_six lin3e554_source
 lin3e668_law lin3f16_older lin3f17_row lin3e93_sweep lin3e20_zone lin3e756_wide lin3f29_tail lin3f30_ten lin3e584_row lin3e786_switch lin3e786_test
 lin3e705_end lin3e659_bound lin3e729_caller lin3e716_iter lin3e663_drift lin3e663_rate lin3f27_fold lin3e653_start lin3f40_gap lin3e626_kind
 lin3e112_cls lin3f02_site lin3f28_entry lin3f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f27_link lin3f44_endv lin3f49_tail
 lin3f74_low lin3f77_gap lin3f31_ten lin3f85_top lin3i30_top lin3v17_cstep lin3v19_hbot lin3x04_pass lin3x04_exits.
Local Notation occRear := lin3x05_site.occRear.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow
 wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition occGap k : Prop := let C:=S (rootDate k) in wideMarker (lowD k 3) (due k 0) C+2<=markerAt 2 C.
Theorem occ_sweep k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> 0<wideMarker d r q -> C mod 2=1 -> (lin3x05_guard.contact k<=AP (dP d))%Z -> occGap k ->
 S C<q /\ markerAt 2 (S C)<=P0K k /\ lin3e719_rewind.sweepable k (S C) (markerAt 2 (S C)) (S (q-S C)).
Proof.
 intros C d r q K Lm Odd XA Gap.
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C (PeanoNat.Nat.lt_le_incl _ _ K) F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (lin3x05_guard.occ_layers k (PeanoNat.Nat.lt_le_incl _ _ K) Lm Odd XA) as (Cq & Gd). fold C d r q in Cq,Gd.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d r in V.
 split;[exact Cq|]. split.
 { unfold markerAt. pose proof (Nat.Div0.mul_div_le (S C+1) 2). lia. }
 intros a J. cbv zeta. fold d r. destruct (Gd a J) as (Pos & Keep & Fit & _).
 split;[exact Pos|]. split;[|split;[exact Keep|exact Fit]].
 destruct a as [|a];cbn [savedCount].
 - rewrite Nat.add_0_r. exact Gap.
 - destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (lin3e663_drift.next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
   change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof Pos as Z.
   rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
Definition childStopO n mode (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let u:=S (rootDate k) in
 forall U h a t g R Fb,
  tailData n q (occRear k U) mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (lin3x05_one.occBottom k U) 0inf).
Theorem stop_of_exitO n mode hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP (lowD k 3)))%Z -> occGap k ->
 trailExit n mode hh cb -> 4<=turnsLeft (S n) hh ->
 childStopO n mode hh cb.
Proof.
 intros k q K7 C0 Lm Odd XA Gap Ex U4 U h a t g R Fb Td Pay. destruct (Ex _ h a t g R Fb Td Pay) as (-> & e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 split;[reflexivity|]. exact (lin3zg_exit.exit_sweep n _ _ hh cb _ _ _ o1 l1 e0 w c x _ K7 C0 Lm U4 (conj (Nat.le_succ_diag_r _) (occ_sweep k K7 Lm Odd XA Gap)) eq_refl Run Mg Cc Sz I).
Qed.
Section Low.
Definition siteLawO n mode : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall U c,lin3x05_site.occSite n U c -> exists dst,c -[tm]->+ dst /\ childSite n q (occRear k U) mode dst.
End Low.
Local Transparent secondOut lin3e668_law.finalCall lin3e223_place.upperP.
End lin3x05_child.

Module lin3x05_law.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e368_origin lin3e36_res lin3e700_space lin3e91_chain lin3e787_stop lin3f01_enter lin3f01_site
 lin3f01_sweep lin3f02_last lin3f02_site.
Local Opaque lin3e223_place.upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3e787_pair.pairSite
 lin3e787_shift.beforeShift lin3f01_trail.headFits lin3f01_trail.tailAt lin3f02_child.atChild lin3e706_single.rearRuns lin3e706_single.finalPlan.
Theorem occ_site_child n U c :
 let k:=level n in let q:=lastTurn k in let mode:=chooseStop k q in
 7<=k -> k mod 4=0 ->
 lin3f01_site.tailGuard n q mode -> lin3x05_site.occSite n U c ->
 exists dst,c -[tm]->+ dst /\ childSite n q (lin3x05_site.occRear k U) mode dst.
Proof.
 intros k q mode K Four Guard Site.
 destruct (four_single n Four) as (E & One).
 destruct (lin3x05_last.site_tailO n U c K Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (turn_facts n q (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:firstIndex false h=i0K k+a).
 { rewrite Ea. unfold trailIndex,pairBase,firstIndex,origin in *. lia. }
 destruct (tail_child n (Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Theorem occ_law_guard n mode :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=mode -> lin3f01_site.tailGuard n q mode -> lin3x05_child.siteLawO n mode.
Proof.
 intros k q K Four Cs Guard U c Site. rewrite <-Cs in *.
 exact (occ_site_child n U c K Four Guard Site).
Qed.
End lin3x05_law.

Module lin3x05_stopf.
Import lin3e41_tow lin3e221_loop lin3b2_rle lin3e9_unit lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place
 lin3e35_kap lin3e700_space lin3e787_stop lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard
 lin3e112_join lin3f11_walk lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3f11_child lin3f16_older
 lin3f17_row lin3f19_count lin3e715_saved.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e787_seed.seedAt previousGaps lastTurn lin3e671_law.rootDate
 wideMarker.
Theorem occ_stop_four n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3e671_law.rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.childStopO n CrossFour (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Stop Ar Lm Odd XA Gap U h a t g R Fb TD Pay. destruct (lin3x05_child.occ_sweep k K7 Lm Odd XA Gap) as (Lt & Mb & Sw).
 exact (lin3zg_exit.four_walk n _ _ _ _ _ K7 K4 (Nat.lt_le_incl _ _ Lt) Mb (lin3zg_exit.sweep_walk k q _ _ _ K7 (Nat.le_succ_diag_r _) (Nat.lt_le_incl _ _ Lt) Sw) h a t g R Fb Stop Ar TD Pay).
Qed.
End lin3x05_stopf.

Module lin3ex7_c_w28_child.
Import lin3e257_measured lin3e555_order lin3e259_index lin3e221_loop lin3r_rules lin3e27_geo lin3e671_law lin3e223_place lin3e83_law lin3e35_kap
 lin3e699_guard lin3e504_hist lin3e668_law lin3e787_stop lin3f01_guard lin3e663_drift lin3f27_link.
Local Opaque lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lastTurn
 lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL
 lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Section WidthS.
Lemma mk_half u : lin3e259_index.markerAt 2 u<=u/2+1.
Proof.
 unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq u 2) as A. pose proof (Nat.div_mod_eq (u+1) 2) as B.
 pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (u+1) 2 ltac:(lia)). lia.
Qed.
Theorem occ_gap k i : (7<=k)%nat -> (64<=pK k)%Z -> i+2<=lin3e259_index.markerAt 2 (S (lin3e671_law.rootDate k)) ->
 (lam2*2^35*lin3e309_factors.base_power k<=lin3e555_order.gainAt lam2 (S (lin3e671_law.rootDate k)) i*(lin3i20_start.cL20*4096*Yq k 20 5))%Z ->
 lin3x05_child.occGap k.
Proof.
 intros K P I H. unfold lin3x05_child.occGap. cbv zeta.
 pose proof (mk_half (S (lin3e671_law.rootDate k))) as M.
 assert (J:i<=S (lin3e671_law.rootDate k)/2) by lia.
 assert (J2:i<=S (lin3e671_law.rootDate k)) by (pose proof (Nat.div_mod_eq (S (lin3e671_law.rootDate k)) 2);lia).
 pose proof (lin3w14_rootg.over_ap k (S (lin3e671_law.rootDate k)) i K P J2 H) as V.
 destruct (lin3e663_drift.reached_bar (lowD k 3) (due k 0%nat) (S (lin3e671_law.rootDate k)) i J V) as [_ W].
 lia.
Qed.
End WidthS.
End lin3ex7_c_w28_child.

Module lin3xe4_stop.
(* the child's stop pass and the root row's sweep from date S C, over any rear B (counterparts of lin3x05_child.occ_sweep, stop_of_exitO, lin3x05_stopf, lin3x05_law) *)
Import lin3e257_measured lin3e669_origin lin3e259_index lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e9_unit lin3e671_law lin3e37_lean
 lin3e108_l1s lin3e223_place lin3e35_kap lin3e91_chain lin3e699_guard lin3e706_single lin3e706_join lin3e107_cfold lin3f01_site lin3e112_join
 lin3f10_guard lin3e714_reserve lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3e715_saved lin3e38_lvl lin3e437_six lin3e554_source
 lin3e668_law lin3f16_older lin3f17_row lin3e93_sweep lin3e20_zone lin3e756_wide lin3f29_tail lin3f30_ten lin3e584_row lin3e786_switch lin3e786_test
 lin3e705_end lin3e659_bound lin3e729_caller lin3e716_iter lin3e663_drift lin3e663_rate lin3f27_fold lin3e653_start lin3f40_gap lin3e626_kind
 lin3e112_cls lin3f02_site lin3f28_entry lin3f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f27_link lin3f44_endv lin3f49_tail
 lin3f74_low lin3f77_gap lin3f31_ten lin3f85_top lin3i30_top lin3v17_cstep lin3v19_hbot lin3x04_pass lin3x04_exits.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow
 wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Definition early k : Prop := let C:=rootDate k in let d:=lowD k 3 in (lin3e573_order.valueAt d (due k 0) C (C/2)<=AP (dP d))%Z.
Theorem miss_sweep k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 7<=k -> 0<wideMarker d r q -> C mod 2=1 -> (lin3e573_order.valueAt d r C (C/2)<=AP (dP d))%Z -> lin3x05_child.occGap k ->
 S C<q /\ markerAt 2 (S C)<=P0K k /\ lin3e719_rewind.sweepable k (S C) (markerAt 2 (S C)) (S (q-S C)).
Proof.
 intros C d r q K Lm Odd XA Gap.
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C (PeanoNat.Nat.lt_le_incl _ _ K) F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (lin3xe4_layers.miss_layers k (PeanoNat.Nat.lt_le_incl _ _ K) Lm Odd XA) as (Cq & Gd). fold C d r q in Cq,Gd.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d r in V.
 split;[exact Cq|]. split.
 { unfold markerAt. pose proof (Nat.Div0.mul_div_le (S C+1) 2). lia. }
 intros a J. cbv zeta. fold d r. destruct (Gd a J) as (Pos & Keep & Fit & _).
 split;[exact Pos|]. split;[|split;[exact Keep|exact Fit]].
 destruct a as [|a];cbn [savedCount].
 - rewrite Nat.add_0_r. exact Gap.
 - destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (lin3e663_drift.next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
   change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof Pos as Z.
   rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia.
Qed.
End lin3xe4_stop.

Module lin3xu3_back.
Import Individual62 lin3b2_rle lin3e20_zone lin3e105_skel lin3e111_marg lin3e525_tick lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard
 lin3f27_link lin3e223_place lin3e257_measured lin3e259_index lin3e671_law lin3e786_switch lin3e774_residue lin3e772_index.
Lemma value_zero d r C : lin3e41_tow.LvD d -> lin3e573_order.valueAt d r C 0=lin3e570_row.rowIn d r C.
Proof. intro D. unfold lin3e573_order.valueAt,lin3e530_ledger.passAt. rewrite lin3e567_order.marker_zero by exact (proj1 (proj2 D)). reflexivity. Qed.
(* The root's own numbers for the reading behind a shorter child: the value at marker 0 (value_zero) and the fee at a root date 1 mod 4 (root_fee). *)
(* a fee that holds the frozen child word with room to spare: true of every fee without an older word behind it *)
Local Opaque p4 BQ lin3e671_law.rootDate lin3e573_order.valueAt lin3h15_e504_hist.due.
Definition fullFee P (g:N) : Prop := (446*(scale P*scale P)<=Z.of_N g<=64*p4 (Pnx P))%Z /\ rN g=3.
(* the older word behind, gap g1 = rest of the fee large enough (15 A / X up to about 400) *)

Section Root.
Variable k : nat.
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis K : 6<=k.
Hypothesis Odd : C mod 2=1.

(* the root's fee at a date 1 mod 4 (no older word) *)
Lemma root_fee : C mod 4=1 -> exists g,lin3e720_land.slots k C=(markerAt 2 C,sixGap P,Some g,None) /\ fullFee P g.
Proof.
 intro M. pose proof (root_date k K) as F. pose proof (lin3x05_one.root_large k K) as L12.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with P in Rg.
 destruct (lin3x05_slot.slots_step k C K F L12 M) as (G & a & Rich & A & S1 & _).
 pose proof (lin3v10_slot.root_slots_one k C K F L12 M) as (G1 & G2). rewrite S1 in G1,G2.
 cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in G1,G2. destruct G1 as (_ & _ & _ & Fe). injection G2 as Re.
 eexists. split;[exact S1|]. pose proof (lin3xu3_num.hold_big P G a Rg Rich A) as B.
 split;[split;[|exact (proj2 Fe)]|exact Re]. pose proof (scale_pos P). change (upperP k) with P in *. nia.
Qed.

End Root.
End lin3xu3_back.
