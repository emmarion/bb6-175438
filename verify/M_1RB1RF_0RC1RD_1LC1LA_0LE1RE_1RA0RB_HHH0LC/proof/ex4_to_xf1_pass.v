(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper
 e197_to_e213_contact e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e221_partial e227_to_e335_child e232_to_e493_land e246_to_h10_exit
 e259_to_i38_budget e289_to_f80_f31_ten e308_factor_to_test e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law
 e395_to_e761_measure e39_to_w08_pow e426_to_f44_endv e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass
 e477_to_f03_head e491_to_e706_join e499_to_e512_hit e56_to_e57_ev e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear
 e679_to_e695_base e687_to_x04_spent e697_to_h22_four e702_to_xs8_enter e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e725_space_to_space
 e72_to_e76_stop e734_to_x03_tape e736_to_x05_slot e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut
 e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life
 ex1_to_ya1_cond ex4_to_xv5_root ex7_to_xu3_back f02_to_zq_fold f11_to_f80_f12_child f14_to_v07_marg f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop
 f78_to_f81_top i02_to_v14_face i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i04_to_w08_occ i04_to_x47_face i05_to_w59_pinchs i12_to_w12_guards
 i24_to_x05_three i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn v15_to_x01_empty v16_foldg_to_modes v18_to_w43_level v19_to_w37_seed
 v20_to_xm9_room v21_cthree_to_cthree w12_to_w14_rootg w14_to_w14_head w14_to_xf5_mark w22_to_xh1_guard w26_to_xt4_ohead w41_rise_to_tail
 w41_to_xt7_root x04_to_zg_exit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w37_stop.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap
 lin3e700_space lin3e787_site lin3e91_chain lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3f01_site
 lin3f02_child lin3f02_site lin3e112_join lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound lin3e716_iter lin3e787_seed lin3e787_visit
 lin3e504_hist lin3e714_train lin3e707_token lin3f11_child lin3e696_law lin3e716_rear lin3e715_saved lin3f18_sweep lin3f16_older lin3f17_row
 lin3e93_sweep lin3v19_hbot lin3x04_pass.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter lin3e653_start.horizonX previousGaps lastTurn
 lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Definition childStopX n (TD:tailRel) (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 forall U h a t g R Fb u m base,
  seedAt k U=(u,m,base) -> TD U h a t g R -> (L6K k<=g)%N ->
  rootDate k<=u /\ u<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft m' hh*(PK k+3)+S (q-u)*(P+3)+c0<=y /\
   y<=turnsLeft m' hh*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den base 0inf).
Lemma stop_of_mode n mode hh c0 : childStopH n mode hh c0 -> childStopX n (fun U=>tailData n (lastTurn (level n)) (lastRear (level n) U) mode) hh c0.
Proof.
 unfold childStopH,childStopX. cbv zeta. intros H U h a t g R Fb u m base Seed TD Pay.
 destruct (H U h a t g R Fb u m base Seed TD Pay) as (-> & X). exact X.
Qed.
Definition childSiteX n (TD:tailRel) U dst : Prop :=
 let m:=S n in let k:=level n in
 exists h a t g R,TD U h a t g R /\ (L6K k<=g)%N /\
 lin3f02_child.atChild m (Fb1R m) (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) dst.
Definition siteLawX n (TD:tailRel) : Prop :=
 forall U c,lin3e787_site.siteAt n U c -> exists dst,c -[tm]->+ dst /\ childSiteX n TD U dst.
Definition wideTail n : tailRel := fun U h a t g R=>
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in
 h=tailPairs q /\ a=tailBase k q /\ t=tailWait q /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 R=trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear d r (S q) (wideMarker d r q) (lastRear k U)).
Lemma four_turns n : let q:=lastTurn (level n) in 2*(18+4*q)+12<=cntA (S n) false ->
 turnsLeft (S n) (18+4*q)=turnsLeft (S n) (tailPairs q)+4 /\ 2*q+22<=P0K (level n).
Proof.
 intros q Rm. pose proof (count_small n) as Cs.
 destruct (turns_spec (S n) (18+4*q) ltac:(lia)) as (_ & E1).
 destruct (turns_spec (S n) (tailPairs q) ltac:(unfold tailPairs;lia)) as (_ & E2).
 unfold tailPairs in *. lia.
Qed.
Theorem lift_read n u m base g Fb : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) -> 0<wideMarker (lowD k 3) (due k 0) (S q) ->
 rootDate k<=u -> u<q -> m<=P0K k -> lin3e719_rewind.sweepable k u m (S (S q-u)) ->
 lin3f11_walk.seriesW k g (tailWait q) (tailSeed (S n)+1) (turnsLeft (S n) (tailPairs q)) (trlO k (lin3e36_res.i0K k+(tailBase k q-2)) (tailWait q) g [] (finalPlan n (tailPairs q))) ->
 2*tailWait q+2*turnsLeft (S n) (tailPairs q)<=cntA (S n) false+2 -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 lin3zg_exit.reads k (turnsLeft (S n) (18+4*q)) (S (q-u)) (PK k+4) (fun y e=>rowAt 19 (upperP k) false y 3 e) base (scE (S n) Fb)
  (incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n (tailPairs q))) (rearRuns n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear (lowD k 3) (due k 0) (S q) (wideMarker (lowD k 3) (due k 0) q) (rearAfter (lowD k 3) (due k 0) u m (S (q-u)) base)))) 0inf).
Proof.
 intros k q K7 K4 Rm U4 Ln Root Lt Mb Sw Ser Sm Pay Cap. destruct (four_turns n Rm) as (E4 & Qs). fold k q in E4,Qs. assert (Tw:tailWait q=2*q+9) by (unfold tailWait;clear;lia).
 destruct (child_entered n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear (lowD k 3) (due k 0) (S q) (wideMarker (lowD k 3) (due k 0) q) (rearAfter (lowD k 3) (due k 0) u m (S (q-u)) base))) Fb K7 K4 Ser ltac:(rewrite Tw;clear;lia) U4 Sm Pay Cap)
   as (e0 & w & c & o1 & l1 & Run & Mg & _ & Sz & I). fold k in Mg,Sz.
 rewrite (proj1 (lin3i47_put.put_rear (lowD k 3) (due k 0) u m q base ltac:(clear - Lt;lia))) in I|-*. replace (S (S q)-u) with (S (S q-u)) in I|-* by (clear - Lt;lia).
 set (v:=turnsLeft (S n) (tailPairs q)) in *. rewrite E4,Tw in *.
 destruct (lin3zg_exit.exit_walk k (S q) u m v (PK k+5) _ base _ K7 ltac:(clear;lia) (or_introl U4) (turns_small n (tailPairs q)) ltac:(clear -Qs;lia) ltac:(clear -Lt;lia) Mb (lin3zg_exit.sweep_walk k (S q) u m base K7 Root ltac:(clear -Lt;lia) Sw)
   _ o1 l1 e0 w c (if lastSide false v then XK else XE) _ Ln Run ltac:(destruct (lastSide false v);exact Mg) ltac:(destruct (lastSide false v);discriminate) ltac:(clear -Sz Qs;destruct (lastSide false v);lia) I)
   as (e & y & o & l & Path & Rw & Y1 & Y2 & I3).
 assert (Ey:S (S q-u)*(upperP k+3)=S (q-u)*(upperP k+3)+(4*PK k+11)) by (replace (S (S q-u)) with (S (S (q-u))) by (clear - Lt;lia);rewrite (Nat.mul_succ_l (S (q-u)));unfold upperP,Pnx;lia).
 rewrite Ey in Y1,Y2. exists e,y,o,l. split;[exact Path|]. split;[exact Rw|]. rewrite Nat.mul_add_distr_r. split;[clear -Y1;lia|]. split;[clear -Y2;lia|exact I3].
Qed.
End lin3w37_stop.

Module lin3w37_chain.
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap
 lin3e91_chain lin3e699_guard lin3e706_single lin3e706_join lin3e107_cfold lin3e112_join lin3f10_guard lin3e714_reserve lin3e787_seed lin3e504_hist
 lin3e714_train lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3e93_sweep lin3e20_zone
 lin3e756_wide lin3f29_tail lin3f30_ten lin3e584_row lin3e786_switch lin3e786_test lin3e137_cnt lin3e705_end lin3f18_sweep lin3e659_bound
 lin3e729_caller lin3e716_iter lin3e768_choose lin3f27_fold lin3e653_start lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry
 lin3f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3f31_ten
 lin3f85_top lin3i30_top lin3v17_cstep lin3v19_hbot.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom lin3e93_sweep.p4 lin3e111_marg.BQ horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker lin3e573_order.valueAt
 lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge rearAfter horizonX secondOut.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3v23_chain.low10R lowa lowb).
Definition childHeadX n (TD:tailRel) hh rc cb (mg3:Z) fr3 : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in
 let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in
 let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 forall U h a t g R Fb,
  TD U h a t g R -> (L6K k<=g)%N ->
   exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rOK mg3 /\
   frontAt mg3 (Pnx P2) fr3 y e /\ low10R n hh cb<=y<=hi3 /\
   y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10 /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
End Low.
End lin3w37_chain.

Module lin3w41_series.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space
 lin3e92_crossz lin3f01_enter lin3e478_moves lin3e705_end lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3x07_fcap lin3e705_gate
 lin3e308_gate lin3f01_site.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem lift_series n q g :
 let k:=level n in let m:=S n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 mergeLift k (20+8*(q+2)) (3+2*(q+2)) -> (L6K k<=g)%N ->
 seriesW k g (tailWait q) (tailSeed m+1) (turnsLeft m (tailPairs q))
   (trlO k (i0K k+(tailBase k q-2)) (tailWait q) g [] (plan k (tailOffset m) (turnsLeft m (tailPairs q)-1))) /\
 1<=tailWait q /\ 2*tailWait q+2*turnsLeft m (tailPairs q)<=cntA m false+2 /\
 1<=turnsLeft m (tailPairs q) /\
 4<=tailBase k q /\ firstIndex false (tailPairs q)=i0K k+tailBase k q /\ 2*tailPairs q+4<=cntA m false.
Proof. intros k m Room Count (Lift & V & _). exact (lin3zg_series.fourth_series n q g Room Count Lift V). Qed.
End lin3w41_series.

Module lin3w41_site.
Import lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e257_measured lin3e41_tow lin3e221_loop
 lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e787_visit lin3e37_lean lin3e223_place lin3e96_ind lin3e787_stop lin3e672_lean lin3e570_row
 lin3e504_hist lin3e137_cnt lin3e91_chain lin3e669_origin lin3e695_base lin3e525_plan lin3e787_site lin3e787_pair lin3e700_space lin3f01_trail
 lin3e710_exact lin3e705_gate lin3e716_turn lin3e716_rear lin3e712_rest lin3w41_band lin3w41_tail.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex headFits tailAt.
Theorem lift_site n U c :
 let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 7<=k -> liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 siteAt n U c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 exists dst,c -[tm]->+ dst /\ (L6K k<=externalGap k q)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q)
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) h (lastRear k U))) dst.
Proof.
 intros k q d r h K H Count (_ & _ & _ & Sel) In Test M Fit Force Digit.
 fold k q in Sel. rewrite (lift_stop k q H) in Sel.
 change (pairSite n q (lastRear k U) MergeFour c) in Sel.
 pose proof (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room.
 destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. pose proof (root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) as L.
 fold d r in V,Rap. fold d in L.
 set (rear:=lastRear k U) in *.
 assert (Old:kept d r (S q) h rear [(passGaps d r (S q) h,None,None)] rear).
 { split;[exact In|]. reflexivity. }
 destruct (turn_kept d r (S q) h rear _ rear V Rap L Test Old M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 change (walks (dP d) (rowIn d r (S q)) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 assert (E0:den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) pre Y).
 { unfold denZ. change (upperP k) with (dP d). rewrite <-Eq. reflexivity. }
 destruct (site_lift_tail n q rear c pre post Y T1 Room (chooses_lift k q K H) Count Sel E0 Act)
   as (dst & Run & Pay & End).
 exists dst. split;[exact Run|]. split;[exact Pay|].
 assert (Out':runsZ (upperP (level n)) post T1=
   trailRuns (previousGaps (level n) (S (lastTurn (level n)))) (putRear d r (S q) h rear)) by exact Out.
 cbv zeta in End. rewrite Out' in End. exact End.
Qed.
End lin3w41_site.

Module lin3w41_stop.
Import lin3e221_loop lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e91_chain
 lin3e699_guard lin3e705_end lin3e709_walk lin3e331_unit lin3f02_site lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound lin3e716_iter
 lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3e707_token lin3e696_law lin3e716_rear lin3e715_saved lin3f18_sweep lin3f16_older
 lin3f17_row lin3e93_sweep lin3v19_hbot lin3x04_pass.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter lin3e653_start.horizonX previousGaps lastTurn
 lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Theorem lift_child_stop n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) ->
 0<wideMarker (lowD k 3) (due k 0) (S q) -> rootCase k (rootDate k) -> seedGap k ->
 lin3w37_stop.childStopX n (lin3w37_stop.wideTail n) (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 W Rm U4 Ln Choice Gap. assert (K7:7<=k) by lia. intros U h a t g R Fb u m base Seed (-> & -> & -> & Cap & ->) Pay.
 destruct (lin3w37_seed.seed_sweep_next k U u m base K7 Ln Choice Gap Seed) as (Root & Lt & Mb & _ & Sw & _). split;[exact Root|]. split;[exact Lt|].
 destruct (lin3w41_series.lift_series n q g (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (Ser & _ & Sm & _).
 unfold lastRear. rewrite Seed. exact (lin3w37_stop.lift_read n u m base g Fb K7 K4 Rm U4 Ln Root Lt Mb Sw Ser Sm Pay Cap).
Qed.
Theorem lift_child_site n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 0<wideMarker (lowD k 3) (due k 0) (S q) -> rootCase k (rootDate k) -> seedGap k ->
 lin3w37_stop.siteLawX n (lin3w37_stop.wideTail n).
Proof.
 intros k q Ek K4 W Rm Ln Choice Gap U c Site. assert (K7:7<=k) by lia.
 destruct (seedAt k U) as [[u m] base] eqn:Seed.
 destruct (lin3w37_seed.seed_sweep_next k U u m base K7 Ln Choice Gap Seed) as (_ & _ & _ & _ & _ & (In & Te & M & Fit & Fo & Di)).
 destruct (lin3w41_site.lift_site n U c K7 W Rm Site In Te M Fit Fo Di) as (mid & Run & Pay & At).
 destruct (lin3f02_site.four_single n K4) as (E & One).
 destruct (lin3w41_series.lift_series n q (lin3e710_exact.externalGap k q) (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (_ & _ & _ & _ & _ & X & N).
 destruct (lin3f02_last.tail_child n (Fb1R (S n)) _ _ _ _ _ mid E One X N At) as (dst & P & F).
 exists dst. split;[exact (progress_trans _ _ _ _ Run P)|].
 do 5 eexists. split;[|exact (conj Pay F)].
 unfold lin3w37_stop.wideTail. cbv zeta. fold k q.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact (lin3w41_band.liftcap k q ltac:(lia) (lin3w41_band.chooses_lift k q K7 W))|reflexivity].
Qed.
End lin3w41_stop.

Module lin3w01_seed.
Import Individual62 lin3e659_bound lin3e663_drift lin3e664_solid lin3e675_zero lin3e716_turn lin3e716_iter lin3e257_measured lin3e259_index
 lin3e504_hist lin3e669_origin lin3e669_align lin3e671_law lin3e695_law lin3e695_low lin3e716_seed lin3e664_prefix lin3e699_guard.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate rootLen lin3e594_prefix.passGaps.
Lemma first_keep k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> rootFirst k C -> forall t,canKeep d r (C+t) (savedCount d r C (markerAt 2 C) t).
Proof.
 intros C d r K X. pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A].
 pose proof (proj1 (proj2 (first_prefix k C K F))) as M.
 destruct (first_initial k C K X) as [J H].
 exact (keep_later d r C _ 0 V eq_refl A (bottom_long k C C K F (le_n _)) M J H (root_marks k C K F)).
Qed.
End lin3w01_seed.

Module lin3w01_gen.
Import lin3e659_bound lin3e664_prefix lin3e257_measured lin3e695_law lin3e221_loop lin3e699_guard lin3e671_law lin3e786_switch lin3e35_kap
 lin3e705_end lin3e504_hist lin3e137_cnt lin3e669_origin lin3e705_gate.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Lemma trail_count n z : level n=z+7 -> 2*(18+4*lastTurn (level n))+12<=cntA (S n) false.
Proof. intro K. exact (proj2 (proj2 (lin3v06_coarse.coarse_turn n z K))). Qed.
End lin3w01_gen.

Module lin3ex4_osite.
Import lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e257_measured lin3e41_tow lin3e221_loop
 lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e37_lean lin3e223_place lin3e96_ind lin3e787_stop lin3e672_lean lin3e570_row lin3e504_hist
 lin3e137_cnt lin3e91_chain lin3e669_origin lin3e695_base lin3e525_plan lin3e787_pair lin3e700_space lin3f01_trail lin3e710_exact lin3e705_gate
 lin3e716_turn lin3e716_rear lin3e712_rest lin3w41_band lin3w41_tail.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex headFits tailAt.
Theorem occ_lift_site n U c :
 let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 7<=k -> liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 lin3x05_site.occSite n U c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 exists dst,c -[tm]->+ dst /\ (L6K k<=externalGap k q)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q)
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) h (lin3x05_site.occRear k U))) dst.
Proof.
 intros k q d r h K H Count (_ & _ & Sel) In Test M Fit Force Digit.
 fold k q in Sel. rewrite (lift_stop k q H) in Sel.
 change (pairSite n q (lin3x05_site.occRear k U) MergeFour c) in Sel.
 pose proof (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room.
 destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. pose proof (root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) as L.
 fold d r in V,Rap. fold d in L.
 set (rear:=lin3x05_site.occRear k U) in *.
 assert (Old:kept d r (S q) h rear [(passGaps d r (S q) h,None,None)] rear).
 { split;[exact In|]. reflexivity. }
 destruct (turn_kept d r (S q) h rear _ rear V Rap L Test Old M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 change (walks (dP d) (rowIn d r (S q)) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 assert (E0:den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) pre Y).
 { unfold denZ. change (upperP k) with (dP d). rewrite <-Eq. reflexivity. }
 destruct (site_lift_tail n q rear c pre post Y T1 Room (chooses_lift k q K H) Count Sel E0 Act)
   as (dst & Run & Pay & End).
 exists dst. split;[exact Run|]. split;[exact Pay|].
 assert (Out':runsZ (upperP (level n)) post T1=
   trailRuns (previousGaps (level n) (S (lastTurn (level n)))) (putRear d r (S q) h rear)) by exact Out.
 cbv zeta in End. rewrite Out' in End. exact End.
Qed.
End lin3ex4_osite.

Module lin3x01_last.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e670_initial lin3e41_tow lin3e221_loop lin3r_rules lin3e20_zone lin3e699_guard lin3e671_law
 lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e504_hist lin3e137_cnt lin3e705_gate lin3e716_iter.
Local Notation uWide := lin3v16_mfour.uWide.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma wide_turns n z : level n=z+7 -> 4^(5+z)<=uWide n /\ uWide n<=16*4^(5+z).
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (lin3v06_coarse.level_system n z K) as S. cbv zeta in S. destruct S as (_ & Z & _ & _ & _ & _ & _ & C2).
 unfold lin3v16_mfour.uWide,lin3e705_gate.tailPairs,turnsLeft,leftCount.
 revert R4 Z C2. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 Z C2.
 destruct (Nat.even c);
  (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
     pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
  intros a b E1 E2;split;lia.
Qed.
End lin3x01_last.

Module lin3w32_wide.
Import lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e257_measured lin3e259_index lin3e668_law
 lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e786_switch lin3e223_place lin3e83_law lin3e35_kap
 lin3e705_end lin3e787_stop lin3e672_lean lin3e570_row lin3e504_hist lin3e137_cnt lin3e91_chain lin3e669_origin lin3e695_base lin3e525_plan
 lin3e787_pair lin3e700_space lin3e705_gate lin3e716_turn lin3e716_rear lin3e716_iter lin3e712_rest.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps secondToll lin3f01_enter.trainRuns
 lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem occ_sizes2 n z qe h : level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in let T:=dP (profile k (S z)) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let u:=turnsLeft (S n) h in let gr:=lin3f27_link.rowGrow d r C (S (S q)) in let gs:=lin3f27_fold.rowsGrow (rowsW k z (secondOcc k)) in
 18+4*q<=h<=18+4*q+4 ->
 PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe /\ qe+gr+gs+gs+4<=lin3e714_train.limit (Pnx (upperP k)) /\ qe+gr+3<=lin3e714_train.limit (upperP k) /\
 qe+wideMarker d r (S q)+2<=lin3e714_train.limit (upperP k).
Proof.
 intros Kz k q C T d r u gr gs Hh Q1 Q2. assert (K:7<=k) by (unfold k;clear - Kz;lia).
 destruct (lin3w11_size.stop_sizes n z qe h (S (S q)) Kz Hh (conj (le_S _ _ (le_n _)) (le_n _)) Q1 Q2) as (A & B & B2). cbv zeta in A,B,B2. fold k q d r T in A,B,B2.
 pose proof (lin3x05_pass.occ_grow k z (PeanoNat.Nat.lt_le_incl _ _ K)) as G. fold gs in G.
 pose proof (lin3w03_size.limit_up k z Kz) as L. fold T in L.
 pose proof (lin3w03_size.root_floor k z) as F. fold T in F.
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4. fold k q in D1,D2,D3,D4.
 pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (Cq:S (rootDate k)<q) by (revert D2 D3 F5;generalize (4^(5+z));clear;intros;lia).
 assert (L2:2*lin3e714_train.limit (upperP k)<=lin3e714_train.limit (Pnx (upperP k))).
 { unfold lin3e714_train.limit. replace (4*Pnx (upperP k)+16) with (2*(2*(4*upperP k+16)-8)) by (unfold Pnx;(clear - k;lia)).
   generalize (upperP k). clear. intro p. rewrite !Nat.pow_2_r. nia. }
 assert (Eg:gr+(dP d+3)<=lin3f27_link.rowGrow d r (rootDate k) (S (S q))+1 /\ wideMarker d r (S q)<=gr).
 { unfold gr,C,lin3f27_link.rowGrow.
   replace (S (S q)-S (rootDate k)) with (S (S q-S (rootDate k))) by (clear - Cq;lia).
   replace (S (S q)-rootDate k) with (S (S (S q-S (rootDate k)))) by (clear - Cq;lia).
   cbn [lin3e716_iter.savedCount].
   replace (S (rootDate k)+(S q-S (rootDate k))) with (S q) by (clear - Cq;lia).
   replace (rootDate k+S (S q-S (rootDate k))) with (S q) by (clear - Cq;lia).
   pose proof (Nat.div_mod_eq (rootDate k) 2) as E1. pose proof (Nat.div_mod_eq (S (rootDate k)) 2) as E2.
   pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(clear;lia)) as E3. pose proof (Nat.mod_upper_bound (S (rootDate k)) 2 ltac:(clear;lia)) as E4.
   rewrite (Nat.mul_succ_l (S (S q-S (rootDate k)))).
   set (w:=S (S q-S (rootDate k))*(dP d+3)). clearbody w. set (j:=wideMarker d r (S q)). clearbody j. set (p:=dP d). clearbody p.
   set (a1:=rootDate k/2) in *. set (a2:=S (rootDate k)/2) in *. set (b1:=rootDate k mod 2) in *. set (b2:=S (rootDate k) mod 2) in *. clearbody a1 a2 b1 b2.
   clear - E1 E2 E3 E4. lia. }
 destruct Eg as (Eg & Ew). change (dP d) with (Pnx (PK k)) in Eg.
 assert (Pq:q<=Pnx (PK k)) by (unfold Pnx,PK;clear - Ls;lia).
 change (upperP k) with (Pnx (PK k)) in F. unfold Pnx at 1 in F.
 split;[exact A|].
 revert B B2 G L F L2 Eg Ew Cq Pq. fold k in q.
 generalize (lin3f27_link.rowGrow d r (rootDate k) (S (S q))) (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)) (wideMarker d r (S q))
  (lin3e714_train.limit (upperP k)) (lin3e714_train.limit (Pnx (upperP k))) (Pnx (PK k)) (rootDate k).
 clearbody gr gs T q. clear. intros. lia.
Qed.
End lin3w32_wide.

Module lin3ex4_ostop.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap
 lin3e700_space lin3e91_chain lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3f02_site lin3e112_join
 lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3e716_rear
 lin3e715_saved lin3f16_older lin3f17_row lin3e93_sweep lin3v19_hbot lin3x04_pass.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter lin3e653_start.horizonX previousGaps lastTurn
 lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Definition childStopOX n (TD:tailRel) (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let u:=S (rootDate k) in
 forall U h a t g R Fb,
  TD U h a t g R -> (L6K k<=g)%N ->
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft m' hh*(PK k+3)+S (q-u)*(P+3)+c0<=y /\
   y<=turnsLeft m' hh*(PK k+3)+S (q-u)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (lin3x05_one.occBottom k U) 0inf).
Definition siteLawOX n (TD:tailRel) : Prop :=
 forall U c,lin3x05_site.occSite n U c -> exists dst,c -[tm]->+ dst /\ lin3w37_stop.childSiteX n TD U dst.
Definition occTail n : tailRel := fun U h a t g R=>
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in
 h=tailPairs q /\ a=tailBase k q /\ t=tailWait q /\ (Z.of_N g<=64*p4 (upperP k))%Z /\
 R=trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear d r (S q) (wideMarker d r q) (lin3x05_site.occRear k U)).
End lin3ex4_ostop.

Module lin3xe9_pass.
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e700_space lin3e712_rest lin3e93_sweep lin3e37_lean lin3e137_cnt lin3e96_ind
 lin3e91_chain lin3f01_trail.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
(* The root row's facts at the date after the last turn, for every root class. *)
Theorem last_rows k : let C:=rootDate k in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 6<=k -> C<q ->
 lin3e664_solid.intact d r (S q) h /\ lin3e664_prefix.permit d r (S q) /\ h<=S q /\ lin3e675_zero.fitsRow d r (S q) h /\ lin3e663_drift.forced d r (S q) /\ lin3e716_turn.digitOK d r (S q).
Proof.
 intros C q d r h K L. destruct (lin3e669_origin.bottom_ready k K) as [V A]. pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 destruct (lin3e696_rise.root_next k C K F) as [W H].
 assert (M:lin3e259_index.markerAt 2 C<=S C) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 pose proof (lin3e716_iter.keep_later d r (S C) (lin3e259_index.markerAt 2 C) 0 V eq_refl A (lin3e669_align.bottom_long k C (S C) K F ltac:(lia)) M W H
   (lin3e696_return.root_later k C K F) (S (q-S C))) as Y.
 cbn [lin3e716_iter.savedCount] in Y. replace (S C+S (q-S C)) with (S q) in Y by lia. replace (S C+(q-S C)) with q in Y by lia. fold h in Y.
 destruct Y as (M' & Fit & Fo & Di & Pe).
 split;[exact (proj1 (proj2 (lin3e664_prefix.usable d r q V)))|]. exact (conj Pe (conj M' (conj Fit (conj Fo Di)))).
Qed.
Definition capOf n : Z := if Nat.eqb (level n mod 4) 2 then mP n else mF n.
Definition headOf n : nat := let k:=level n in if Nat.eqb (k mod 4) 2 then lin3e456_mar.sweep_size (S n)+PK k+3 else PK k+4.
Definition qeLift n : nat := headOf n+lin3v16_mfour.uWide n*(PK (level n)+3)+tailWait (lastTurn (level n)).
(* The lifted trail on both regular routes: the front stands before the rear with some residue. *)

Section Zero.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Definition qeZero m : nat := qeLift m+upperP (level m)+3.
Lemma cap_zero : lin3v14_face.capF n (S z) (capOf n).
Proof.
 assert (N4:3<=n) by (clear - Kz Z1;unfold level in Kz;lia). unfold capOf. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - exact (lin3ex4_pass.cap_pinch n0 z M N4).
 - exact (lin3ex4_pass.cap_fold n0 z M N4).
Qed.
(* visit end S q and marker 0 there = visit end q, front FE, size + unit *)
Theorem size_zero : lin3ex4_pass.sizeP n z (capOf n) lin3f27_link.FE (qeZero n) (18+4*q).
Proof.
 assert (N4:3<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 destruct (lin3w37_stop.four_turns n Cnt) as (E4 & _).
 destruct (lin3v16_four.turns_any n 0 ltac:(clear;lia)) as (V1 & V2). rewrite Nat.add_0_r in V1,V2. cbv zeta in V1,V2.
 unfold lin3ex4_pass.sizeP. cbv zeta. split;[discriminate|]. split;[clear;lia|]. rewrite E4 in *.
 change (turnsLeft (S n) (tailPairs q)) with (lin3v16_mfour.uWide n) in *.
 assert (EP:P+1=4*PK k+9) by (change (Pnx (PK k)+1=4*PK k+9);unfold Pnx;clear;lia).
 assert (Eh:PK k+3<=headOf n<=lin3e456_mar.sweep_size (S n)+PK k+4 /\ headOf n<=13*PK k+66).
 { unfold headOf. cbv zeta. destruct (Nat.eqb _ _);clear - Sw;lia. }
 unfold qeZero,qeLift. unfold tailWait.
 rewrite Nat.mul_add_distr_r. generalize dependent (lin3v16_mfour.uWide n*(PK k+3)). intros uX.
 split;[clear - EP Eh;lia|]. split;[clear - V1 V2;lia|]. split;[clear - EP Eh;lia|exact cap_zero].
Qed.
End Zero.
End lin3xe9_pass.

Module lin3xf1_pass.
(* The stop at visit count S (S q): MergeFour in the lift band (R from 9 on) with marker 0 of the root row still there at the date S q, on the pinch and
   on the fold. bOf and frLift give the front after the stop, size_lift its size. No root date, no parity and no fact about row two enters. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e700_space lin3e712_rest lin3e93_sweep lin3e37_lean lin3e137_cnt lin3e96_ind
 lin3e91_chain lin3f01_trail.
Local Notation capOf := lin3xe9_pass.capOf.
Local Notation headOf := lin3xe9_pass.headOf.
Local Notation qeLift := lin3xe9_pass.qeLift.
Local Notation uWide := lin3v16_mfour.uWide.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition bOf n : bool := if Nat.eqb (level n mod 4) 2 then negb (Nat.even (uWide n)) else Nat.even (uWide n).
Definition frLift n : lin3f27_link.front := lin3i39_rows.entryFront (bOf n).
Section Stop.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Theorem size_lift : lin3ex4_pass.sizeP n z (capOf n) (frLift n) (qeLift n) (18+4*q+4).
Proof.
 assert (N4:3<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 pose proof (lin3ex4_pass.sweep_le n N4) as Sw. pose proof (lin3v16_mfour.turns_wide n) as (V1 & V2).
 assert (Eu:turnsLeft (S n) (18+4*q+4)=uWide n).
 { unfold lin3v16_mfour.uWide,lin3e705_gate.tailPairs. f_equal. clear. lia. }
 assert (Eh:PK k+3<=headOf n<=lin3e456_mar.sweep_size (S n)+PK k+4 /\ 7<=headOf n /\ headOf n<=13*PK k+66).
 { unfold lin3xe9_pass.headOf. cbv zeta. pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - Kz;lia))) as Bg. assert (Bp:7<=PK k) by (clear - Bg;unfold PK;lia). destruct (Nat.eqb _ _);clear - Sw Bp;lia. }
 unfold lin3ex4_pass.sizeP. cbv zeta. rewrite Eu.
 split;[unfold frLift,lin3i39_rows.entryFront;destruct (bOf n);discriminate|]. split;[clear;lia|].
 unfold lin3xe9_pass.qeLift,lin3e705_gate.tailWait. generalize dependent (uWide n*(PK k+3)). intros uX.
 split;[clear - Eh;lia|]. split;[clear - V1 V2;lia|]. split;[clear - Eh;lia|].
 exact (lin3xe9_pass.cap_zero n0 z Kz Z1 Rt).
Qed.
End Stop.
End lin3xf1_pass.
