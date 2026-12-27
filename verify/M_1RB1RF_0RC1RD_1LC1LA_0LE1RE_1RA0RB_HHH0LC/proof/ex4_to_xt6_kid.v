(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e103_to_xv8_ftr e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low
 e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e259_to_i38_budget e289_to_f80_f31_ten e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e39_to_e365_tight e39_to_w08_pow e426_to_f44_endv e437_to_e566_core
 e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e648_to_x93_return e650_to_xv4_visit
 e674_to_i47_put e678_to_e716_rear e679_to_e695_base e687_to_x04_spent e697_to_h22_four e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo
 e724_to_f80_f23_bottom e736_to_x05_slot e74_to_e196_spill e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step
 e84_to_zq_form e93_to_e612_life ex1_to_ya1_cond ex4_to_xf1_pass ex7_to_xu3_back exv_to_exv_rows f02_to_zq_fold f11_to_f80_f12_child f14_to_v07_marg
 f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop i12_to_w12_guards i24_to_x05_three v04_band_to_bsite v15_to_x01_empty v16_to_xt6_lser
 v18_to_w43_level v19_to_w37_seed v21_cthree_to_cthree v23_to_x04_dec w12_to_w14_rootg w14_to_w14_head w14_to_x04_exits w14_to_xf5_mark w14_to_y03_kid
 w22_to_xh1_guard w24_to_xs9_two w26_to_xt4_ohead w41_to_xt3_two w41_to_xt7_root w60_to_xp0_stop xd9_to_xv3_route xp0_to_xt6_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3ex4_kid.
(* the stops that the child takes as they are; CrossOne has its own law there (lin3xu5_kid) *)
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Definition stopM (s:stopKind) : option lin3e787_stop.stopKind := match s with
   Two => Some lin3e787_stop.CrossTwo | Three => Some lin3e787_stop.CrossThree | Four => Some lin3e787_stop.CrossFour | Full => Some lin3e787_stop.MergeTwo | _ => None end.
Lemma size_ok k s : 7<=k -> 33<=cbOf s (PK k)<=4*PK k+9 /\ 8*lastTurn k+36<=2*hhOf s (lastTurn k)<=8*lastTurn k+42.
Proof. intro K. pose proof (lin3x04_step.pk_big k K) as B. destruct s;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf];(split;[clear -B;lia|clear;lia]). Qed.
Lemma guard_of n mode : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=mode -> lin3f01_guard.tailArith k q mode ->
 lin3f03_guard.tailFour k q mode -> lin3f01_site.tailGuard n q mode.
Proof. intros k q K Cs _ F. pose proof (lin3f03_guard.last_four n (PeanoNat.Nat.lt_le_incl _ _ K)) as G. cbv zeta in G. fold k q in G. rewrite Cs in G. exact (G F). Qed.
Theorem occ_law_merge n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3v04_band.fullBand k q -> lin3x05_child.siteLawO n lin3e787_stop.MergeTwo.
Proof.
 intros k q K Four B U c Site. fold k q.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3x05_merge.occ_merge_band n U c (PeanoNat.Nat.lt_le_incl _ _ K) B Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
End lin3ex4_kid.

Module lin3xs9_three.
(* Row three's visit at the bottom of the rows, when the register arrives as KV, at a root date 3 mod 4 (third_bottom_V). *)
Import lin3b2_rle lin3e20_zone lin3e525_tick lin3e671_law lin3e223_place lin3e35_kap lin3f10_guard lin3e714_reserve lin3e714_train lin3e786_fields
 lin3e38_lvl lin3e786_switch lin3e668_law lin3e93_sweep lin3e557_fields lin3e720_land lin3e720_law lin3e722_place lin3e722_price lin3e724_save
 lin3e724_origin lin3e39_sz lin3e42_fast.
Local Opaque lin3e699_pin.measured lin3e716_iter.rearAfter lin3e653_start.horizonX lin3e712_rest.previousGaps lin3e699_guard.lastTurn
 lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA placed merged slots secondOut.
Theorem third_bottom_V r k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rOK r -> rOK (r+2) -> 7<=k -> 12<=C -> C mod 4=3 ->
 Z.to_nat (r-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin r (p4 P) KV 0 (S q) 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+3*P+7) 3 e /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P R0 R2 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 destruct (lin3i24_root.third_facts k C (PeanoNat.Nat.lt_le_incl _ _ K) F L12 H) as (L & Pair). fold u P in Pair.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 destruct (lin3w24_slot.pair_from_V r P _ _ q s R0 L Pair Q Lim A) as (obj & len & e & Run & End & Dn).
 exists obj,len,e. split;[exact Run|].
 split;[exact (lin3i06_rear.margin_mono (r+1) (r+2) _ _ _ _ _ _ ltac:(unfold rOK in R0;lia) (lin3f27_link.p4_nonneg _) End)|].
 unfold rootBottom. cbv zeta. fold C. rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 H). fold u.
 unfold lin3e716_fields.originalRear. fold P. exact (Dn _).
Qed.
End lin3xs9_three.

Module lin3xs9_part.
(* The parts of the child level over a first root. stopAny: a stop ends in rootArrive; rootAny: the root row and row two can be walked from there.
   stop_of_T, root_two and root_three give the parts from the earlier laws. *)
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap
 lin3e91_chain lin3e699_guard lin3e706_single lin3e706_join lin3e107_cfold lin3e112_join lin3f10_guard lin3e714_reserve lin3e787_seed lin3e504_hist
 lin3e714_train lin3e696_law lin3e38_lvl lin3e437_six lin3e554_source lin3e730_pass lin3e668_law lin3f16_older lin3e93_sweep lin3e20_zone
 lin3e756_wide lin3f29_tail lin3f30_ten lin3e584_row lin3e786_switch lin3e786_test lin3e137_cnt lin3e705_end lin3f18_sweep lin3e659_bound
 lin3e729_caller lin3e716_iter lin3e768_choose lin3f27_fold lin3e653_start lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry
 lin3f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3f31_ten
 lin3f85_top lin3i30_top lin3v17_cstep lin3v19_hbot.
Local Notation F1 := lin3f27_link.F1.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation secondOut := lin3e786_switch.secondOut.
Local Opaque lin3e27_geo.lam2 initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e786_fields.rootBottom rearAfter p4 lin3e111_marg.BQ horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Definition rootArrive k y e : Prop := margin 19 (p4 (upperP k)) KE 0 y 3 e \/ lin3w14_stop.tightRoot k /\ margin 19 (p4 (upperP k)) KV 0 (S y) 3 e.
Definition stopAny n (TD:tailRel) (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 forall U h a t g R Fb,
  TD U h a t g R -> (L6K k<=g)%N ->
  C<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rootArrive k y e /\
   turnsLeft m' hh*(PK k+3)+S (q-C)*(P+3)+c0<=y /\
   y<=turnsLeft m' hh*(PK k+3)+S (q-C)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (lin3e786_fields.rootBottom k U) 0inf).
Definition rootAny n (rc c0:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rootFirst k C /\ 2*P+6<=rc<=3*P+7 /\
 forall U y e,
  2*P+39<=y -> S (q-C)*(P+3)+c0<=y -> y+3*P+12<=limit P -> rootArrive k y e ->
  exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 21 (p4 (Pnx P)) K1 1 (y+rc) 3 e' /\
   den (lin3e786_fields.rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Theorem stop_of_T n mode hh c0 : lin3w14_stop.childStopT n mode hh c0 ->
 stopAny n (fun U=>lin3f01_site.tailData n (lastTurn (level n)) (lin3e787_visit.lastRear (level n) U) mode) hh c0.
Proof.
 intros Pass. unfold stopAny. cbv zeta. intros U h a t g R Fb Td Pay. unfold lin3w14_stop.childStopT in Pass. cbv zeta in Pass.
 destruct (Pass U h a t g R Fb Td Pay) as (-> & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 split;[exact Lt|]. exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|]. split;[exact Low|]. split;[exact Up|exact I].
Qed.
Theorem root_two n c0 :
 let k:=level n in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> rootFirst k C -> 12<=C -> C mod 4=2 -> rootAny n (2*P+6) c0.
Proof.
 intros k C P K7 First L12 Ph. unfold rootAny. cbv zeta. fold k C P. split;[exact First|]. split;[lia|].
 intros U y e Ylo Low Yhi [Rw|[_ Rw]].
 - exact (proj2 (proj2 (lin3v19_hbot.child_root_twoH n c0 K7 First L12 Ph)) U y e Ylo Low Yhi Rw).
 - assert (L2:y+(2*P+3)+1<=limit (2*P+1)) by (clear -Yhi;unfold limit in *;rewrite Nat.pow_2_r in *;nia).
   destruct (lin3xs9_two.second_bottom_V 19 (p4 P) k U y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
     (lin3f27_link.p4_nonneg _) K7 L12 Ph Ylo L2 Rw) as (obj & len & e' & Run & Mg & I). fold C P in Mg,I.
   exists obj,len,e'. split;[exact Run|]. split;[|exact I].
   replace (y+(2*P+6)) with (y+(2*P+3)+3) by lia. exact Mg.
Qed.
Theorem root_three n c0 :
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 32<=c0 -> rootFirst k C -> 12<=C -> C mod 4=3 -> C+3<=q -> rootAny n (3*P+7) c0.
Proof.
 intros k q C P K7 C0 First L12 Ph Cq3. unfold rootAny. cbv zeta. fold k q C P. split;[exact First|]. split;[lia|].
 intros U y e Ylo Low Yhi [Rw|[_ Rw]].
 - exact (proj2 (proj2 (lin3v19_hbot.child_root_threeH n c0 K7 C0 First L12 Ph Cq3)) U y e Ylo Low Yhi Rw).
 - pose proof (proj1 (regPL k 1 ltac:(lia))) as F1. change (976<=P) in F1.
   assert (Y4:Pnx P+36<=y).
   { assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
     assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
     clear -Low E4 EP F1 C0. unfold Pnx. lia. }
   destruct (lin3xs9_three.third_bottom_V 19 k U y e ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) K7 L12 Ph Y4 Yhi Rw) as (obj & len & e' & Run & Mg & I). fold C P in Mg,I.
   exists obj,len,e'. split;[exact Run|]. split;[|exact I].
   replace (y+(3*P+7)) with (y+3*P+7) by lia. exact Mg.
Qed.
Local Opaque secondOut.
End lin3xs9_part.

Module lin3xs9_rewind.
(* the walk over the root rows down to a First root from any later date; the last unit may have nothing saved behind it. *)
Import Individual62 lin3e675_zero lin3e699_guard lin3e699_bound lin3e696_room lin3e786_fields lin3f18_sweep lin3b2_rle lin3e9_unit lin3e20_zone
 lin3e35_kap lin3e38_lvl lin3e41_tow lin3e108_l1 lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e525_tick lin3e573_order
 lin3e659_bound lin3e663_drift lin3e669_origin lin3e671_law lin3e714_reserve lin3e714_train lin3e716_rear lin3e717_paid lin3e594_prefix lin3e716_iter
 lin3e695_drop lin3e695_base lin3e259_index lin3e663_rate lin3e664_head lin3e695_law lin3e718_law lin3e717_lean lin3e718_object lin3e718_paid
 lin3e719_rewind lin3f16_older lin3f17_item lin3e93_sweep lin3f17_row lin3f80_f17_row lin3e787_seed lin3e787_visit lin3e719_init.
Local Notation tightAtC := lin3w14_rewind.tightAtC.
Local Opaque lastTurn lin3e27_geo.lam2 rootDate valueAt wideMarker.
Theorem root_sweep_next k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 let m:=markerAt 2 C in let h:=wideMarker d r C in
 7<=k -> 0<wideMarker d r (S q) -> rootFirst k C ->
 0<wideMarker d r q /\ sweepable k (S C) h (S (q-C)) /\ savedCount d r (S C) h (S (q-C))=wideMarker d r (S q).
Proof.
 intros C d r q m h K Ln First.
 assert (Case:seedCase k C m) by (left;split;[exact First|split;reflexivity]).
 destruct (seed_keep k C m (PeanoNat.Nat.lt_le_incl _ _ K) Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (room_past k C (PeanoNat.Nat.lt_le_incl _ _ K) F) as Rm. pose proof (proj1 (turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) as Ts. fold q in Ts.
 destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 assert (Pos:forall a,a<=S (q-C) -> 0<wideMarker d r (C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (C+a) 0 (S q-(C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (C+a+(S q-(C+a))) with (S q) in I by lia. lia. }
 split;[pose proof (Pos (q-C) ltac:(lia)) as X;replace (C+(q-C)) with q in X by lia;exact X|]. split.
 - intros a J. cbv zeta. fold d r. change h with (wideMarker d r C). rewrite <-(lin3w14_rewind.saved_shift d r C m a).
   replace (S C+a) with (C+S a) by lia.
   split;[exact (Pos (S a) ltac:(lia))|]. split;[|split;[exact (Ready (S a))|]].
   + cbn [savedCount]. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (next_bar d r (C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
     rewrite (Nat.add_succ_r C a) in Z |- *. lia.
   + cbn [savedCount]. rewrite Nat.add_succ_r. exact (previous_valid k (C+a) (PeanoNat.Nat.lt_le_incl _ _ K)).
 - cbn [savedCount]. f_equal. lia.
Qed.
Theorem rewind_tight mg k t (f:bool) w s :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in let P:=upperP k in
 let m:=markerAt 2 C in let h:=wideMarker d r C in
 (1<=mg)%Z -> 7<=k -> 0<wideMarker d r q -> rootFirst k C -> 1<=t -> sweepable k (S C) h t ->
 64<=w -> w+S t*(P+3)+m+1+(if f then 1 else 0)<=limit P+savedCount d r (S C) h t ->
 rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  (rowAt mg P false y 3 e \/ tightAtC k C m /\ margin mg (p4 P) KV 0 (S y) 3 e) /\
  y+savedCount d r (S C) h t=w+S t*(P+3)+m+(if f then 1 else 0) /\
  forall B,den (rearAfter d r C m (S t) B) 0inf=obj (den B 0inf).
Proof.
 intros C d r q P m h R K Lm First T1 Sw Q L A.
 destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & H & Alt & Keep & G & _). fold C d r q m h in Cq,Mb,H,Alt,Keep,G.
 assert (Hm:h<=m) by (destruct Alt as [J|[J _]];lia).
 assert (Lb:savedCount d r (S C) h t<=h).
 { clear -Sw. assert (W:forall x,sweepable k (S C) h x -> savedCount d r (S C) h x<=h).
   { induction x as [|x IH];intro S0;[exact (le_n _)|].
     pose proof (proj1 (proj2 (S0 x ltac:(lia)))) as X. fold d r in X.
     specialize (IH (fun a J=>S0 a ltac:(lia))). cbn [savedCount]. lia. }
   exact (W _ Sw). }
 rewrite Nat.mul_succ_l in L.
 destruct (rewind_c mg k (S C) h t R K ltac:(fold C;lia) Sw f w s Q ltac:(fold d r P;lia) A)
   as (o1 & l1 & e1 & y1 & Run1 & Rw & Y & I1). fold d r P in Rw,Y,I1.
 assert (F1:(match t with 0=>f | S _=>false end)=false) by (destruct t;[lia|reflexivity]).
 rewrite F1 in Rw.
 assert (Y':y1+savedCount d r (S C) h t=w+t*(P+3)+h+(if f then 1 else 0)) by (destruct t;[lia|exact Y]).
 clear Y.
 destruct (lin3w14_rewind.strip_last_c mg k C m y1 e1 R K (le_n _) H Alt Keep G ltac:(lia) ltac:(fold d r h P;lia) Rw)
   as (o2 & l2 & e2 & Run2 & End & I2). fold d r h P in End,I2.
 exists (fun x=>o1 (o2 x)),(l1+l2),e2,(y1+P+3+(m-h)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[rewrite Nat.mul_succ_l;lia|].
 intro B. rewrite lin3w14_rewind.rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
End lin3xs9_rewind.

Module lin3xs9_lift.
(* The child's lifted MergeFour stop as a stop part (lift_stop_any). *)
Import lin3e221_loop lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e91_chain
 lin3e699_guard lin3e705_end lin3e709_walk lin3e331_unit lin3f02_site lin3f10_guard lin3e714_reserve lin3e213_train lin3e659_bound lin3e716_iter
 lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3e707_token lin3e696_law lin3e716_rear lin3e715_saved lin3f18_sweep lin3f16_older
 lin3f17_row lin3e93_sweep lin3v19_hbot lin3x04_pass.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured rearAfter lin3e653_start.horizonX previousGaps lastTurn
 lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Theorem lift_stop_any n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) ->
 0<wideMarker (lowD k 3) (due k 0) (S q) -> lin3e695_law.rootFirst k (rootDate k) ->
 lin3xs9_part.stopAny n (lin3w37_stop.wideTail n) (18+4*q) (PK k+4).
Proof.
 intros k q Ek K4 W Rm U4 Ln First. assert (K7:7<=k) by lia.
 unfold lin3xs9_part.stopAny. cbv zeta. fold k q.
 intros U h a t g R Fb TD Pay. unfold lin3w37_stop.wideTail in TD. cbv zeta in TD. fold k q in TD.
 destruct TD as (-> & -> & -> & Cap & ->).
 assert (Seed:lin3e787_seed.seedAt k U=(rootDate k,lin3e259_index.markerAt 2 (rootDate k),lin3e786_fields.rootBottom k U)).
 { unfold lin3e787_seed.seedAt. cbv zeta. destruct (lin3e787_seed.first_dec k (rootDate k)) as [X0|NF];[reflexivity|contradiction]. }
 destruct (lin3xs9_rewind.root_sweep_next k K7 Ln First) as (Lm & Sw & Sv).
 destruct (lin3w14_rewind.root_sweep k K7 Lm First) as (Lt & Mb & _). fold q in Lt,Sw,Sv,Lm.
 set (C:=rootDate k) in *. set (m:=lin3e259_index.markerAt 2 C) in *.
 split;[exact Lt|].
 destruct (lin3w37_stop.four_turns n Rm) as (E4 & Qs). fold k q in E4,Qs. rewrite E4.
 destruct (lin3w41_series.lift_series n q g (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Rm (lin3w41_band.chooses_lift k q K7 W) Pay) as (Ser & T1 & Sm & _ & _ & _ & _).
 fold k in Ser.
 destruct (child_entered n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear (lowD k 3) (due k 0) (S q) (wideMarker (lowD k 3) (due k 0) q) (lastRear k U))) Fb K7 K4 Ser T1 U4 Sm Pay Cap)
   as (e0 & w & c & o1 & l1 & Run & Mg & Cc & Sz & I).
 set (v:=turnsLeft (S n) (tailPairs q)) in *. set (P:=upperP k) in *. set (b:=lastSide false v) in *. fold k in Run,Mg,Sz,I. fold P in Mg.
 pose proof (turns_small n (tailPairs q)) as U1. fold k v in U1.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 set (x:=if b then XK else XE).
 destruct (lin3e715_saved.saved_gaps k (S q) (PeanoNat.Nat.lt_le_incl _ _ K7)) as (Len & Tg). cbv zeta in Len.
 set (L:=wideMarker (lowD k 3) (due k 0) (S q)) in *.
 pose proof (older_count k (S q) K7) as Oc.
 assert (Q2:S q/2<=S q) by (apply Nat.Div0.div_le_upper_bound;(clear - q;lia)).
 assert (Lq:L<=S q) by lia.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 assert (Tq:S (S (q-C))<=P0K k+1) by (clear - Big C Lt Qs k q;lia).
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;clear;lia).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=v*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Tw:tailWait q=2*q+9) by (unfold tailWait;(clear - q;lia)). rewrite Tw in Sz.
 assert (Ne:previousGaps k (S q)<>[]) by (intro E;rewrite E in Len;cbn [length] in Len;(clear - C L Len Ln Lt q;lia)).
 assert (Old:exists e1 o2 l2,lin3f79_base.StepOKL e0 o2 l2 e1 /\ rowAt 19 P b (w+L) 3 e1 /\
   forall B,den (trailRuns (previousGaps k (S q)) B) 0inf=o2 (den B 0inf)).
 { assert (Q64:64<=w) by (destruct b;(clear - Big C E4 EK Lt Mu4 Sz T1 Tw U4 k q v; lia)).
   assert (Lim:w+length (previousGaps k (S q))<=limit P) by (rewrite Len,EL;clear -Sz M1 Lq Qs EK;destruct b;(clear - EK L Lq M1 Qs Sz k q v;lia)).
   assert (P128:128<=P) by (rewrite EP,EK;(clear - Big C Lt k q;lia)).
   assert (R19:lin3f10_guard.rOK 19) by (unfold lin3f10_guard.rOK;(clear;lia)).
   pose proof (big_price P P128) as Y64.
   change (upperP k) with P in Tg.
   assert (M19:margin 19 (p4 P) (rowK b) (rowH b) w c e0).
   { destruct b;exact (lin3i06_rear.margin_mono 18 19 (p4 P) _ _ _ _ _ ltac:((clear; lia)) ltac:(pose proof (four_pos P);(clear - P Y64; lia)) Mg). }
   destruct (previousGaps k (S q)) as [|g0 gs];[congruence|].
   inversion Tg as [|? ? [Bd R3] Tg2];subst. cbn [length] in Lim,Len.
   assert (Jk:rowK b<>KV) by (destruct b;discriminate).
   destruct (lin3e714_train.scale_marker 19 P _ _ w c e0 g0 ltac:((clear; lia)) P128 ltac:((clear - C Lim Lt P Q64 q; lia)) Jk M19 Bd) as (d & Vd & Md).
   rewrite R3 in Md.
   destruct (tagged_train 19 P _ _ gs ltac:((clear; lia)) P128 Jk Tg2 (S w) d ltac:((clear - Q64; lia)) ltac:((clear - Lim P; lia)) Md) as (e1 & E1 & Me).
   exists e1. do 2 eexists.
   split;[refine (lin3f79_base.vtrainC_okL (g0::gs) _ _ _);cbn [vtrain];rewrite Vd;exact E1|].
   split;[replace (w+L) with (S w+length gs) by (clear - C L Len Lt q;lia);exact Me|].
   intro B. rewrite trailRuns_den,markers. reflexivity. }
 destruct Old as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 destruct (lin3xs9_rewind.rewind_tight 19 k (S (q-C)) b (w+L) e1 ltac:((clear; lia)) K7 Lm First ltac:((clear - C Lt q; lia)) Sw
   ltac:(clear -Sz Mu4 EK Big;destruct b;(clear - Big EK L Mu4 Sz k q v; lia))
   ltac:(fold P C m;rewrite EL;clear -Sz M1 M2 Mb Lq Qs EK;destruct b;(clear - C EK L Lq M1 M2 Mb P Qs Sz k m q v; lia)) Rw1)
   as (o3 & l3 & e & y & Path & Rw & Y & I3).
 fold P C m in Rw,Y,I3. rewrite Sv in Y. fold L in Y.
 assert (Ey:S (S (q-C))*(P+3)=S (q-C)*(P+3)+(4*PK k+11)).
 { rewrite (Nat.mul_succ_l (S (q-C))). clear - C EP Lt P k q;lia. }
 rewrite Ey in Y.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact Rw|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz;destruct b;lia|].
 split;[rewrite Nat.mul_add_distr_r;clear -Y Sz Mb Qs;destruct b;lia|].
 rewrite I,I2. unfold lastRear. rewrite Seed. fold q.
 rewrite (proj1 (lin3i47_put.put_rear (lowD k 3) (due k 0) C m q (lin3e786_fields.rootBottom k U) ltac:((clear - C Lt q; lia)))).
 replace (S (S q)-C) with (S (S (q-C))) by lia. rewrite I3. reflexivity.
Qed.
End lin3xs9_lift.

Module lin3xt6_kid.
Import lin3r_rules lin3k_phi lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3w48_fast lin3ex4_kid lin3xt6_core lin3xt6_route.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation CrossThree := lin3e787_stop.CrossThree.
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Theorem site_law_strip n : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_site.threeRoom n q -> lin3x04_site.siteLaw n CrossThree.
Proof.
 intros k q K Four Cs Guard U c Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3xp0_stop.three_site n U c K Cs Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Theorem occ_law_strip n : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_site.threeRoom n q -> lin3x05_child.siteLawO n CrossThree.
Proof.
 intros k q K Four Cs Guard U c Site.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3xp0_stop.three_siteO n U c K Cs Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K))) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K)) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.

Lemma cb_small n : 3*PK (level n)+8<=4*PK (level n)+9.
Proof. generalize (PK (level n)). intro x. lia. Qed.
Import lin3xt6_three.
Theorem three_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_read.leanBandX n -> 4<=lin3e705_end.turnsLeft (S n) (20+4*q) ->
 lin3x04_exits.trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 Stop (Gd & Lh & Lr) U4. cbv zeta in Lh,Lr. fold k q in Gd,Lh,Lr. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 assert (H:18+4*q+2=20+4*q) by (clear;lia).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (three_exit_route n (route_kid n K7 Ev Lc) q rear h a t g R Fb) as X. cbv zeta in X. fold k in X.
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 destruct (X K7 eq_refl Stop Gd Lh Lr (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Room2 ltac:(rewrite H;exact U4) TD Pay) as (Eh & Et & L). clear X.
 split;[exact (eq_trans Eh H)|].
 change (kidLand n Fb h a t g R (outP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2))) 3) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3f11_child.count_small n) as Cs. fold k in Cs.
 assert (W:outW (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2)))=lin3e705_end.turnsLeft (S n) h*(PK k+3)+(3*PK k+8)+S (3+2*(q+2))).
 { rewrite <-Eh. unfold outW,route_kid. cbn [rt_w]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold outP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Cs Room2. lia.
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Pk : (64<=pK k)%Z.
Hypothesis Wd : lin3xp0_stop.threeWideP k.
Lemma strip_parts : lin3xp0_site.threeRoom n q /\ 4<=lin3e705_end.turnsLeft (S n) (20+4*q) /\ lin3x04_exits.trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 assert (K:7<=k) by (clear -Ek;lia). destruct Wd as (Cs & Ed). fold q in Cs,Ed.
 pose proof (lin3xp0_read.lean_strip n (PeanoNat.Nat.lt_le_incl _ _ K) Cs Ed) as Lb.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20. cbv zeta in U20.
 split;[exact (proj1 Lb)|]. split;[exact U20|exact (three_exit_kid n K K4 Cs Lb U20)].
Qed.
Theorem kid_strip : rootCase k (rootDate k) -> seedGap k ->
 exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (20+4*q) (3*PK k+8).
Proof.
 intros RC Sg. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) CrossThree).
 split;[exact (site_law_strip n K K4 (proj1 Wd) Gd)|].
 exact (lin3w37_stop.stop_of_mode n CrossThree _ _ (lin3x04_stop.stop_of_exit n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) RC Sg Ex U)).
Qed.
Theorem kid_strip_first : rootFirst k (rootDate k) -> lin3x04_site.siteLaw n CrossThree /\ lin3w14_stop.childStopT n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intro Fi. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 split;[exact (site_law_strip n K K4 (proj1 Wd) Gd)|]. exact (lin3w14_stop.stopT_of_exit n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) Fi Ex U).
Qed.
Theorem kid_strip_occ : rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.siteLawO n CrossThree /\ lin3x05_child.childStopO n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). destruct strip_parts as (Gd & U & Ex).
 split;[exact (occ_law_strip n K K4 (proj1 Wd) Gd)|]. exact (lin3x05_child.stop_of_exitO n _ _ _ K (cb_small n) (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) Odd Ca Og Ex U).
Qed.
End Stop.
End lin3xt6_kid.
