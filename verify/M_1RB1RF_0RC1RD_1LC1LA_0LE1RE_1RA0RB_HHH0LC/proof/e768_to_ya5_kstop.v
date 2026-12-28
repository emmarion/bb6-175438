(* 45 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e101_to_i18_meter e110_to_e766_turn
 e112_to_e216_room e121_to_e202_path e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e206_to_e618_low e20_to_xh4_ser
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf
 e27_to_e38_up e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow
 e40_to_e273_merge e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e478_to_f03_fits e494_to_h10_route e495_to_e498_short
 e516_to_e581_gate e556_to_i44_tape e573_to_e601_four e595_to_e595_range e623_to_w03_size e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e724_to_xv5_poly
 e726_to_xu2_inst e74_to_e96_ind e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e84_to_e734_frozen e89_to_e701_range e9_to_e16_pi
 ex4_to_xp0_read exi_to_xt2_walk exi_to_xx3_fit exv_to_zg_exit f01_to_xw2_walk f10_to_f10_stage f80_to_xv9_deep f80_to_zh8_top h96_to_xt6_three r_to_t_count
 v06_to_x47_face v07_to_xw2_touch xm9_to_xs8_wroute.
From L3 Require lin3x71_child.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation enoughSlot := lin3e776_enough.enoughSlot.

Module lin3xi2_gone.
(* Row three after row two's extra visit when row three's marker 0 is gone at the added date h = thirdLength x: its price at marker 0 is over AP, and the
   toll may be paid or not. The bounds used: the price of marker 0 at h lies between 8.5 X and 64 X (AP is 8 X), and the first two markers at h-1 cost at
   most 5.5 X. *)
Import lin3e41_tow lin3e9_unit lin3e38_lvl lin3e40_w4 lin3w11_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation AP := lin3e9_unit.AP.
Lemma ap_room k j d r : (6<=k)%nat -> isRow k j d r -> 11*4^Z.of_nat (dP d)<=2*AP (dP d) /\ AP (dP d)<=8*4^Z.of_nat (dP d).
Proof.
 intros K (_ & _ & _ & Ep & _). rewrite Ep,(lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))).
 pose proof (size_pow _ (size_ge k j (lin3r_rules.le_4_6 _ K))). lia.
Qed.
Local Open Scope nat_scope.
End lin3xi2_gone.

Module lin3x05_shape.
Import lin3e221_loop lin3e671_law.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque rootDate.
Lemma root_big n z : level n=z+7 -> 2*(8*level n+64)<=rootDate (level n).
Proof.
 intro K. destruct (lin3v06_coarse.coarse_root n z K) as [_ R2]. cbv zeta in R2.
 pose proof (lin3v06_grow.pow_lin z) as P. lia.
Qed.
End lin3x05_shape.

Module lin3xs4_parts.
(* After the contact only the suffix kind and its length matter. *)
Import lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap.
Local Notation profile := lin3e584_row.profile.
Theorem finish_contact n i w (R:list run) M q fl e :
 let k:=level n in let T:=dP (profile k i) in
 k=i+6 -> lin3f47_edge.fullAt k i w -> lin3f49_tail.contactTail k i R ->
 2*T+1<=q<=16*T -> lin3v14_face.capF n i M ->
 lin3i44_tape.atGM M (S n) (12+Z.of_nat i) T (fl,3) q (runsZ T w R) e ->
 exists dst,e -[tm]->+ dst /\ lin3v05_end.entW n i dst.
Proof.
 intros k T K Full (s & p & Ns & Sf & Pw) Q Cap At.
 destruct (lin3zh8_top.rear_hold (12+Z.of_nat i) M n k i w R q fl e
   ltac:(clear - K;lia) ltac:(clear;lia) Full Q At) as (mid & bb & q' & Lq & Hq & Run & Rear).
 pose proof (lin3v05_end.end_facts n i q' p K ltac:(fold k T;clear - Q Lq Hq;lia) Pw) as B.
 destruct (lin3v11_rear.contact (12+Z.of_nat i+3) (S n) (S i) _ _ R _ _ bb M mid
   ltac:(clear;lia) (f_equal S K) Sf Ns B Cap Rear) as (dst & Go & Nx).
 exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run Go) Nx).
Qed.
End lin3xs4_parts.

Module lin3i47_put.
Import Individual62 lin3e659_bound lin3e716_rear lin3e716_iter.
Local Opaque wideMarker.
Local Transparent rearAfter savedCount.
Lemma put_rear d r u0 m0 q B :
 u0<=q ->
 lin3e716_rear.putRear d r (S q) (wideMarker d r q) (rearAfter d r u0 m0 (S (q-u0)) B)=
   rearAfter d r u0 m0 (S (S q)-u0) B /\
 savedCount d r u0 m0 (S (S q)-u0)=wideMarker d r (S q).
Proof.
 intro H. replace (S (S q)-u0) with (S (S (q-u0))) by lia. split.
 - transitivity (lin3e716_rear.putRear d r (u0+S (q-u0)) (savedCount d r u0 m0 (S (q-u0)))
     (rearAfter d r u0 m0 (S (q-u0)) B));[|reflexivity].
   unfold savedCount. replace (u0+S (q-u0)) with (S q) by lia. replace (u0+(q-u0)) with q by lia. reflexivity.
 - unfold savedCount. replace (u0+S (q-u0)) with (S q) by lia. reflexivity.
Qed.
End lin3i47_put.

Module lin3v04_series.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e221_full lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e700_space
 lin3f01_enter lin3e478_moves lin3e705_end lin3f11_walk lin3f01_site.
Local Opaque trailIndex.
Theorem merge_series n q g :
 let k:=level n in let m:=S n in let i:=20+8*(q+2) in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables k (i+2) t -> ~mergeOK k (i+2) t -> (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m i t h a u Room Count En No Pay. destruct (turn_facts n q Room) as (K & J & E & _). fold k in K,J,E. rewrite J in E.
 destruct (lin3h96_even.unpaid k (i+2) t K En (four_valid _ _ _ E (i+2) t ltac:(unfold i,t;lia)) No) as (Lo & Up).
 exact (lin3h96_even.stop_even n q 2 1 t (i+2) g Room Count ltac:(lia) ltac:(lia) ltac:(unfold t;lia) ltac:(unfold i;lia) ltac:(fold k;lia) ltac:(fold k;lia) Pay).
Qed.
End lin3v04_series.

Module lin3v04_tail.
Import lin3e221_loop lin3r_rules lin3e308_test lin3e368_origin lin3e92_inv lin3e35_kap lin3e700_space lin3e787_after lin3e787_stop lin3e787_pair lin3f01_site
 lin3e701_range.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem tail_merge_base n q rear c :
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 (15*deficit ka (j+2) (2+S d)<=352*4^Z.of_nat (PK ka))%Z ->
 pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear MergeTwo dst.
Proof.
 intros ka j d Room Test Max Site.
 apply (tail_merge_full n q rear c Room Test);[|exact Site].
 destruct (turn_facts n q Room) as (K & J & E & _). fold ka in K,J,E.
 pose proof (four_valid _ _ _ E) as V. fold j d in V.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 apply (lin3v04_base.base_merge ka (j+2) (S d) K V2);[|exact Max].
 destruct Site as (_ & s & m & _ & _ & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 exact (proj1 After).
Qed.
End lin3v04_tail.

Module lin3v19_hbot.
Import lin3e221_loop lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard lin3e705_end.
Local Opaque lastTurn lin3e671_law.rootDate.
Definition baseH n h :=
 let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in let P:=upperP k in
 turnsLeft (S n) h*(PK k+3)+S (q-C)*(P+3).
Lemma turns_small n h : turnsLeft (S n) h<=P0K (level n).
Proof. exact (lin3zg_exit.turns_small n h). Qed.
End lin3v19_hbot.

Module lin3i09_gate.
Import lin3e699_guard lin3e699_bound lin3e699_space lin3e223_cycle.
Local Opaque lastTurn.
Theorem gates_last k :
 let q:=lastTurn k in 6<=k -> gates k (20+8*q+8) (S (S (3+2*q))).
Proof.
 intros q K. destruct (turn_spec k K) as (L & _ & Ok). fold q in L,Ok.
 pose proof (mature_room k K) as F.
 destruct q as [|p] eqn:E;[lia|].
 pose proof (proj2 (gates_exact k p (lin3r_rules.le_4_6 _ K) ltac:(lia)) (Ok p ltac:(lia))) as G.
 replace (20+8*S p+8) with (20+8*(p+2)) by lia.
 replace (S (S (3+2*S p))) with (3+2*(p+2)) by lia. exact G.
Qed.
End lin3i09_gate.

Module lin3x04_exits.
Import lin3e221_loop lin3b2_rle lin3e20_zone lin3e712_rest lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e700_space lin3e787_stop lin3e699_guard
 lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3e213_train lin3e707_token lin3e93_sweep lin3x04_pass.
Definition trailExit n mode (hh cb:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear h a t g R Fb,
  tailData n q rear mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\ exists e w c x obj len,
   lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ exitAt x 18 (p4 (upperP k)) w c e /\ (c=3 \/ x=XK /\ c=5) /\
   turnsLeft (S n) h*(PK k+3)+cb+1<=w<=turnsLeft (S n) h*(PK k+3)+cb+2+P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
    =obj (den (trailRuns (previousGaps k q) rear) 0inf).
(* a stop with an older word on the child *)
Import lin3e137_cnt lin3xt6_route lin3xs8_wcore lin3xs8_wroute.
Theorem kid_exit n mode : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> 4<=turnsLeft (S n) (20+4*q) -> mode=CrossThree \/ mode=MergeTwo ->
 olderPrice n q -> (partialSpace n q -> 2*(18+4*q)+12<=cntA (S n) false -> olderSeries n q) ->
 trailExit n mode (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 U4 Md Pr Ser rear h a t g R Fb TD Pay. fold k q in TD |- *.
 pose proof (PeanoNat.Nat.lt_le_incl _ _ K7) as K6. pose proof (room_to_cross n K6) as Room. pose proof (last_room n K6) as Room2. fold k q in Room,Room2.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc). assert (Eh:20+4*q=18+4*q+2) by (clear;lia). rewrite Eh in *.
 destruct (older_exit n (route_kid n K7 Ev Lc) q mode rear h a t g R Fb Md Pr (Ser Room Room2) U4 TD Pay) as (-> & -> & (e & obj & len & Run & M & I)).
 split;[reflexivity|]. fold k in Run,M,I. set (u:=turnsLeft (S n) (18+4*q+2)) in *.
 assert (Ts:lin3h94_tail.tailSeedO false (S n)=1) by (change (tailSeed (S n)=1);unfold tailSeed;rewrite Ev,Lc;reflexivity).
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs. destruct (large_scale k ltac:(clear - K7;lia)) as (Big & _).
 unfold behindP in M. fold k in M. rewrite Ts in M. change (lastSide (rt_f (route_kid n K7 Ev Lc)) u) with (lastSide false u) in M.
 change (rt_w (route_kid n K7 Ev Lc)) with (PK k+4) in M. change (rt_x (route_kid n K7 Ev Lc)) with 0 in M.
 match type of M with olderX _ _ _ _ ?w _ _=>exists e,w,3,(if lastSide false u then XV else XK),obj,len end.
 split;[exact Run|]. split;[destruct (lastSide false u);exact M|]. split;[left;reflexivity|]. split;[|exact I].
 destruct (lastSide false u);(clear - Cs Room2 Big;lia).
Qed.
Theorem merge_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3v04_band.fullBand k q -> 4<=turnsLeft (S n) (20+4*q) ->
 trailExit n MergeTwo (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 B U4. pose proof (PeanoNat.Nat.lt_le_incl _ _ K7) as K6. pose proof (stop_exact k q K6 eq_refl) as Test.
 rewrite (lin3v04_band.full_stop _ _ B) in Test.
 exact (kid_exit n MergeTwo K7 K4 U4 (or_intror eq_refl) (lin3v08_full.merge_older n q K6 eq_refl B Test)
   (fun R1 R2 g=>lin3v04_series.merge_series n q g R1 R2 (proj1 (proj2 Test)) (proj2 (proj2 Test)))).
Qed.
Theorem one_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossOne -> tailArith k q CrossOne -> 4<=turnsLeft (S n) (18+4*q) ->
 trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4. unfold trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 pose proof (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room. fold k q in Room.
 pose proof (last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 pose proof (lin3f16_gates.previous_gates k q (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl (proj1 Room)) as Gt.
 destruct (lin3f16_price.carried_token k _ _ s mm ltac:(clear - K7;lia) Gt CD) as ((T1 & T2) & T3).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s mm)-2)%Z).
 { rewrite Hg. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in T1,T2,T3.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact T3. }
 pose proof (lin3e787_stop.stop_exact k q (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [stopSpec] in Bad.
 pose proof (four_pos (upperP k)) as Fp.
 rewrite <-Hh in U4.
 destruct (lin3v16_one.one_series n q g Room Room2 Gt Bad Ar Pay) as (Ser & U1 & Sm & A4 & Xa & N0).
 fold k in Ser,A4,Xa. set (d:=3+2*(q+2)) in *.
 rewrite <-Hh in Ser,Sm,A4,Xa,N0. rewrite <-Ea in Ser,A4,Xa.
 set (u:=turnsLeft (S n) h) in *. set (b:=lastSide false u). subst t.
 destruct (lin3xs8_wroute.kid_entered n h a d g R Fb K7 K4 A4 Xa N0 Ser ltac:(unfold d;clear;lia) U4 Sm Pay ltac:(fold k;clear -T2 Fp;lia))
   as (e & w0 & c & obj & len & Run & Mg & Cc & Sz & I).
 fold k u b in Run,Mg,Cc,Sz,I. rewrite Rg in Cc.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 split;[exact Hh|].
 exists e,w0,c,(if b then XK else XE),obj,len.
 split;[exact Run|]. split;[destruct b;exact Mg|].
 split;[destruct Cc as [->|(X & ->)];[left;reflexivity|right;rewrite X;split;reflexivity]|].
 split;[destruct b;(clear - Cs Room2 Sz d k q u;lia)|].
 rewrite I,HR. reflexivity.
Qed.
End lin3x04_exits.

Module lin3x04_stop.
Import lin3e221_loop lin3e35_kap lin3e699_guard lin3e705_end.
Local Opaque lastTurn.
Lemma turns_any6 n z hh :
 let k:=level n in let q:=lastTurn k in
 k=z+6 -> hh<=20+4*q -> 4<=turnsLeft (S n) hh.
Proof.
 intros k q Ek Hh.
 pose proof (lin3v15_turn.turns_four_any6 n z Ek) as U. unfold lin3v08_fold.uT in U. fold k q in U.
 unfold turnsLeft in *.
 refine (Nat.le_trans _ _ _ U (Nat.Div0.div_le_mono _ _ 2 _)). lia.
Qed.
Lemma turns_any n z hh :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> hh<=20+4*q -> 4<=turnsLeft (S n) hh.
Proof.
 intros k q Ek Hh.
 pose proof (lin3v15_turn.turns_four_any n z Ek) as U. unfold lin3v08_fold.uT in U. fold k q in U.
 unfold turnsLeft in *.
 refine (Nat.le_trans _ _ _ U (Nat.Div0.div_le_mono _ _ 2 _)). lia.
Qed.
End lin3x04_stop.

Module lin3xi2_step.
(* Over a First root the rear lastRearB is the root row from its date C on, followed by the runs of the slots at C. *)
Import lin3e257_measured lin3e259_index lin3e695_law lin3r_rules lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e504_hist lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation lastRearB := lin3e787_visit.lastRearB.
Local Opaque rootDate rearAfter upperP lastTurn.
Lemma first_rearB k B : let C:=rootDate k in lin3e695_law.rootFirst k C ->
 lastRearB k B=rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (mk2 C) (S (lastTurn k-C)) (lin3e729_slots.slotRuns (upperP k) (lin3e720_land.slots k C) B).
Proof.
 intros C F. unfold lin3e787_visit.lastRearB,lin3e787_seed.seedB. cbv zeta. fold C.
 destruct (lin3e787_seed.first_dec k C) as [_|N];[|contradiction].
 unfold lin3e787_seed.bottomB,lin3e716_fields.originalRear,lin3e729_slots.slotRuns. cbv zeta. fold C.
 destruct (lin3e720_land.slots k C) as [[[a G] x] b]. reflexivity.
Qed.
End lin3xi2_step.

Module lin3xt6_reg.
(* The regular routes together.  RegRoute n RT M: the route's pass is a run of the machine with meter M, head digit 1, residue bound 8 (pinch: startMeter, fold: initial_width).
   reg_pinch and reg_fold are the two instances. *)
Import Individual62 lin3xt6_core lin3xt6_route.
Record RegRoute n (RT:Route false n) (M:N->Z) : Prop := mkReg {
 rg_r : rt_r RT=8%Z; rg_x : rt_x RT=1;
 rg_land : forall Fb h a t g R Q Rr,rt_land RT Fb h a t g R Q Rr -> metLand false n M Fb h a t g R Q Rr }.
Lemma reg_pinch n Ev Two : RegRoute n (route_odd n Ev Two) (wP n).
Proof. split;[reflexivity|reflexivity|intros;assumption]. Qed.
Lemma reg_fold n Ev One : RegRoute n (route_even false n Ev One) (wF n).
Proof. split;[reflexivity|reflexivity|intros;assumption]. Qed.
End lin3xt6_reg.

Module lin3xs4_stop.
(* The stop as a part of a regular level, for any rear. siteR is the site with the rear a variable; StopOK is all that a level step needs of a stop: a
   pass at visit count S q (onePass) or S (S q) (twoPass), and its sizes (lin3ex4_pass.sizeP). *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e223_place lin3e83_law lin3e35_kap lin3e705_end
 lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation selected := lin3e787_site.selected.
Local Opaque wideMarker upperP lastTurn previousGaps.
Definition siteR n (rear:list run) (c:Q*tape) : Prop :=
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) mode /\ selected n q rear mode c.
Definition onePass n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear (c:Q*tape),siteR n rear c -> exists mid,c -[tm]->+ mid /\
  lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q)) (den rear) mid.
Definition twoPass n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 forall rear (c:Q*tape),siteR n rear c -> exists mid,c -[tm]->+ mid /\
  lin3i03_meter.metAt M (S n) (lin3i47_metfront.frontR 9 (upperP k) fr (qe+wideMarker d r (S q)))
   (den (lin3e716_rear.putRear d r (S q) (wideMarker d r q) rear)) mid.
Definition leaves n (mm:nat) (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 (mm=S q /\ onePass n M fr qe) \/ (mm=S (S q) /\ lin3xf5_scan.lastFits (lowD k 3) (lin3e504_hist.due k 0) (S q) /\ twoPass n M fr qe).
Definition stopAt n i (mm:nat) : Prop := exists M fr qe h,leaves n mm M fr qe /\ lin3ex4_pass.sizeAt n i M fr qe h.
Definition StopOK n z := stopAt n (S z).
Theorem site_zero n B c : lin3e787_site.siteB n B c -> siteR n (lin3e787_visit.lastRearB (level n) B) c.
Proof. intros (_ & T & S). exact (conj T S). Qed.
(* From the site to the trail, for any rear. *)
Import lin3e368_origin lin3e787_site.
Theorem occ_merge_base n rear c :
 let k:=level n in let q:=lastTurn k in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 6<=k -> chooseStop k q=MergeTwo ->
 (15*lin3e701_range.deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k))%Z ->
 siteR n rear c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q rear MergeTwo dst.
Proof.
 intros k q j d K Stop Max (Test & Site).
 fold k q in Test,Site. rewrite Stop in Test,Site. cbn [selected] in Site.
 exact (lin3v04_tail.tail_merge_base n q _ c (lin3e700_space.room_to_cross n K) Test Max Site).
Qed.

Theorem occ_merge_band n rear c :
 let k:=level n in let q:=lastTurn k in
 6<=k -> lin3v04_band.fullBand k q -> siteR n rear c ->
 exists dst,c -[tm]->* dst /\ lin3f01_site.tailSite n q rear MergeTwo dst.
Proof.
 intros k q K B Site.
 exact (occ_merge_base n rear c K (lin3v04_band.full_stop _ _ B) (lin3v04_band.full_deficit k K B) Site).
Qed.
Theorem site_roomO n rear c :
 let k:=level n in let q:=lastTurn k in let mode:=lin3e787_stop.chooseStop k q in
 6<=k -> lin3f01_site.roomGuard n q mode -> siteR n rear c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear mode dst.
Proof.
 intros k q mode K Guard (Test & Site).
 exact (lin3f01_site.selected_tail n q _ mode c (lin3e700_space.room_to_cross n K)
   (lin3f01_site.last_room n K) Test Guard Site).
Qed.
Local Notation readR := lin3ex4_pass.readR.
Theorem read_one n mode M fr qe : let k:=level n in let q:=lastTurn k in
 6<=k -> lin3e787_stop.chooseStop k q=mode -> lin3f01_site.roomGuard n q mode -> readR n mode M fr qe -> onePass n M fr qe.
Proof.
 intros k q K Stop Rg Rd. unfold onePass. cbv zeta. intros rear c Site.
 pose proof (site_roomO n rear c K) as ST. cbv zeta in ST. fold k q in ST. rewrite Stop in ST.
 destruct (ST Rg Site) as (c1 & R0 & Ts). destruct (Rd _ c1 Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
(* The three passes behind ordinary trails. CrossOne leaves a
   single gap. CrossThree and MergeTwo leave the older word.
   stopW x c is the size behind the stop at pair 18+4q+x: the route's register, x pairs less turns, and c for what lies behind the last gap. *)
Import lin3xt6_core lin3xt6_route lin3xt6_reg lin3xs8_wcore lin3xs8_wroute lin3i03_meter lin3e36_res lin3f01_site lin3f01_guard lin3e709_walk lin3e456_mar.
Local Notation size_of := lin3ex4_pass.size_of.
Local Notation cap_pinch := lin3ex4_pass.cap_pinch.
Local Notation cap_fold := lin3ex4_pass.cap_fold.
Local Notation gapsJ k := (wideMarker (lowD k 3) (lin3e504_hist.due k 0) (lastTurn k)).
Definition stopW n (RT:Route false n) x c := let k:=level n in let q:=lastTurn k in
 rt_w RT-(lin3e705_end.tailSeed (S n)+1)+turnsLeft (S n) (18+4*q+x)*(PK k+3)+2*q+c.
Section Reg.
Variables (n:nat) (RT:Route false n) (M:N->Z).
Hypothesis RG : RegRoute n RT M.
Let k := level n.
Let q := lastTurn k.
Hypothesis K : 6<=k.
Hypothesis J0 : 0<gapsJ k.
Local Notation u x := (turnsLeft (S n) (18+4*q+x)).
Local Notation Mt := (M (Fb1R (S n))).
Lemma reg_size : 422<=PK k /\ tailSeed (S n)<=7 /\ 64<=rt_w RT<=3*PK k+20.
Proof. pose proof (lin3v08_fold.pk_low n) as P. pose proof (rt_size RT) as Z. pose proof (rt_tag RT) as T.
change (lin3h94_tail.tailSeedO false (S n)) with (tailSeed (S n)) in T. fold k in P,Z. lia. Qed.
Lemma reg_turns x : x<=3 -> 4<=u x.
Proof.
 intro X. assert (Kz:level n=k-6+6) by (fold k;clear - K;lia). destruct (Nat.eq_dec x 3) as [->|X3];[exact (lin3w24_fold.turns_four36 n _ Kz)|].
 apply (lin3x04_stop.turns_any6 n _ _ Kz). fold k q. clear - X X3. lia.
Qed.
Lemma reg_floor x c : x<=3 -> 7<=c -> 64<=stopW n RT x c.
Proof. intros X C. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) (reg_turns x X)). destruct reg_size as (P & T & W). unfold stopW. fold k q. lia. Qed.
(* the saved gaps behind a stop of size stopW x c *)
Lemma reg_gaps s c x w rear src mid : stopW n RT x w+gapsJ k+2<=lin3e714_train.limit (upperP k) -> x<=3 -> 7<=w -> (c=3 \/ s<>None) ->
 src -[tm]->+ mid -> metAt Mt (S n) (lin3v08_fold.gapS (p4 (upperP k)) s (stopW n RT x w) c) (den (trailRuns (previousGaps k q) rear)) mid ->
 exists dst,src -[tm]->+ dst /\ metAt Mt (S n) (lin3h97_link.frontS 9 (upperP k) (match s with None=>lin3f27_link.FE | Some b=>lin3i39_rows.entryFront b end)
  (stopW n RT x (match s with None=>w-1 | _=>w end)+gapsJ k)) (den rear) dst.
Proof.
 intros Lim X C Cc Run At. pose proof (reg_floor x w X C) as Q64.
 refine (lin3v08_fold.read_gaps n Mt s c _ _ rear src mid ltac:(fold k;clear - K;lia) Q64 ltac:(fold k;clear - Lim;lia) (fun _=>J0) _ _ Run At).
 - destruct Cc as [Cc|Cc];[left;exact Cc|right;exact (conj Cc J0)].
 - fold k. destruct s;[apply Nat.add_0_r|]. unfold stopW. fold k q. clear - C. lia.
Qed.
Theorem one_stop : chooseStop k q=CrossOne -> tailArith k q CrossOne -> stopW n RT 0 7+gapsJ k+2<=lin3e714_train.limit (upperP k) ->
 lin3ex4_pass.readR n CrossOne Mt (lin3i39_rows.entryFront (lastSide (rt_f RT) (u 0))) (stopW n RT 0 7).
Proof.
 intros Stop Ar Lim. pose proof RG as [Er Ex Ld]. pose proof (lin3e700_space.room_to_cross n K) as Room. destruct reg_size as (_ & T7 & W8).
 pose proof (reg_turns 0 ltac:(clear;lia)) as U4.
 pose proof (lin3i09_gate.gates_last k K) as Gt. pose proof (stop_exact k q K eq_refl) as Bad. rewrite Stop in Bad.
 rewrite Nat.add_0_r in U4.
 unfold lin3ex4_pass.readR. cbv zeta. intros rear src (h & a & t & g & R & (Ea & s & mm & CD & TDm) & Pay & At). cbv zeta in TDm.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3f16_price.carried_token k _ _ s mm ltac:(clear - K;lia) Gt CD) as ((T1 & T2) & _). fold k q in Ea,Hh,Ht,Hg,HR. subst h t a R.
 destruct (lin3v16_one.one_series n q g Room (lin3f01_site.last_room n K) Gt Bad Ar Pay) as (Ser & _ & Sm & A4 & Xa & N).
 pose proof (lin3e213_train.four_pos (upperP k)) as Fp.
 pose proof (wide_route false n RT (Fb1R (S n)) (18+4*q) _ (3+2*(q+2)) g (trailRuns (previousGaps k q) rear) A4 Xa N ltac:(clear;lia) Sm U4 Ser Pay
   ltac:(rewrite Hg;unfold bigToken in *;fold k;clear - T1 T2 Fp;lia)) as L.
 apply Ld in L. destruct (L src At) as (mid & Run & (e & W & G & t' & (c & _ & Me) & Rest)). unfold wideW in Me. rewrite Er,Ex in Me. fold k in Me.
 change (lin3h94_tail.turnsLeftO false (S n) (18+4*q)) with (turnsLeft (S n) (18+4*q)) in Me.
 change (lin3h94_tail.tailSeedO false (S n)) with (tailSeed (S n)) in Me.
 rewrite Nat.add_0_r. set (b:=lastSide (rt_f RT) (turnsLeft (S n) (18+4*q))) in *.
 refine (reg_gaps (Some b) c 0 7 rear src mid Lim ltac:(clear;lia) (le_n 7) (or_intror _) Run _);[discriminate|]. exists e,W,G,t'. split;[|exact Rest].
 unfold lin3v08_fold.gapS,lin3i39_walk.entryR,stopW. unfold entryX in Me. fold k q. rewrite Nat.add_0_r.
 destruct b;match type of Me with lin3e714_reserve.margin _ _ _ _ ?x _ _ =>
   replace x with (rt_w RT-(tailSeed (S n)+1)+turnsLeft (S n) (18+4*q)*(PK k+3)+2*q+7) in Me by (clear - T7 W8;lia) end;exact Me.
Qed.
(* CrossThree and the merge of two *)
Theorem older_stop mode : mode=CrossThree \/ mode=MergeTwo -> olderPrice n q -> olderSeries n q -> stopW n RT 2 (2*PK k+14)+gapsJ k+2<=lin3e714_train.limit
   (upperP k) ->
 let b:=lastSide (rt_f RT) (u 2) in lin3ex4_pass.readR n mode Mt (if b then lin3f27_link.FE else lin3f27_link.F1) (stopW n RT 2
   (2*PK k+(if b then 13 else 14))).
Proof.
 intros Md Price Ser Lim b. pose proof RG as [Er Ex Ld]. destruct reg_size as (_ & T7 & W8). unfold lin3ex4_pass.readR. cbv zeta.
 intros rear src (h & a & t & g & R & TD & Pay & At).
 destruct (older_exit n RT q mode rear h a t g R (Fb1R (S n)) Md Price Ser (reg_turns 2 ltac:(clear;lia)) TD Pay) as (-> & -> & L). apply Ld in L.
 destruct (L src At) as (mid & Run & Me).
 unfold behindP,olderX in Me. rewrite Er,Ex in Me. fold k q b in Me. change (lin3h94_tail.tailSeedO false (S n)) with (tailSeed (S n)) in Me.
 replace (rt_w RT+u 2*(PK k+3)+S (3+2*(q+2))-(tailSeed (S n)+1)+(2*PK k+3)+3+(if b then 1-1 else 0)) with (stopW n RT 2 (2*PK k+14)) in Me
   by (unfold stopW;fold k q;clear - T7 W8;destruct b;lia).
 clearbody b. destruct b.
 - replace (2*PK k+13) with (2*PK k+14-1) by (clear;lia).
   exact (reg_gaps None 3 2 (2*PK k+14) rear src mid Lim ltac:(clear;lia) ltac:(clear;lia) (or_introl eq_refl) Run Me).
 - exact (reg_gaps (Some true) 3 2 (2*PK k+14) rear src mid Lim ltac:(clear;lia) ltac:(clear;lia) (or_introl eq_refl) Run Me).
Qed.
End Reg.
Theorem merge_stop n RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in 6<=k -> 0<gapsJ k -> lin3v04_band.fullBand k q ->
 stopW n RT 2 (2*PK k+14)+gapsJ k+2<=lin3e714_train.limit (upperP k) ->
 let b:=lastSide (rt_f RT) (turnsLeft (S n) (18+4*q+2)) in onePass n (M (Fb1R (S n))) (if b then lin3f27_link.FE else lin3f27_link.F1) (stopW n RT 2
   (2*PK k+(if b then 13 else 14))).
Proof.
 intros RG k q K J0 B Lim b. pose proof (stop_exact k q K eq_refl) as Test. rewrite (lin3v04_band.full_stop _ _ B) in Test.
 unfold onePass. cbv zeta. intros rear c Site. destruct (occ_merge_band n rear c K B Site) as (c1 & R0 & Ts).
 destruct (older_stop n RT M RG K J0 MergeTwo (or_intror eq_refl) (lin3v08_full.merge_older n q K eq_refl B Test)
   (fun g=>lin3v04_series.merge_series n q g (lin3e700_space.room_to_cross n K) (lin3f01_site.last_room n K) (proj1 (proj2 Test)) (proj2
   (proj2 Test))) Lim rear c1 Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
(* pinch and fold: their regular route, and the sizes of every pass that ends on it *)
Lemma regular_route n0 i : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=i+6 -> k mod 4=2 \/ k mod 4=3 ->
 exists RT M,RegRoute n RT M /\ forall fr x c,fr<>lin3f27_link.FV -> x<=3 -> 7<=c<=3*PK k+17 -> lin3ex4_pass.sizeAt n i (M (Fb1R (S n))) fr (stopW n RT x c) (18+4*q+x) /\
  stopW n RT x c+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k).
Proof.
 intros n k q Kz R. assert (N4:2<=n) by (clear - Kz;unfold k,level in Kz;lia).
 assert (Reg:exists RT M,RegRoute n RT M /\ lin3v14_face.capF n i (M (Fb1R (S n))) /\ PK k+4<=rt_w RT-(lin3e705_end.tailSeed
   (S n)+1)<=lin3e456_mar.sweep_size (S n)+PK k+3).
 { destruct R as [M2|M3].
   - destruct (lin3i05_law.two_left n M2) as (Ev & Tw). exists (route_odd n Ev Tw),(wP n). split;[apply reg_pinch|]. split;[exact (cap_pinch n0 i M2 N4)|].
     cbn [rt_w route_odd]. unfold lin3e705_end.tailSeed. rewrite Ev,Tw. fold k. unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC. clear. lia.
   - destruct (lin3i16_three.three_left n M3) as (Ev & Tw). exists (route_even false n Ev Tw),(wF n). split;[apply reg_fold|].
   split;[exact (cap_fold n0 i M3 N4)|].
     cbn [rt_w route_even]. unfold lin3e705_end.tailSeed. rewrite Ev,Tw. fold k. unfold lin3e456_mar.sweep_size,lin3e196_num.sizeC. clear. lia. }
 destruct Reg as (RT & M & RG & Cap & Wb).
 exists RT,M. split;[exact RG|]. intros fr x c Fr X C. assert (S:lin3ex4_pass.sizeAt n i (M (Fb1R (S n))) fr (stopW n RT x c) (18+4*q+x)).
   { apply (size_of n i _ _ _ x X Fr);[unfold stopW;fold k q;clear - Wb C;lia|unfold stopW;fold k q;clear - Wb C;lia|exact Cap]. }
   split;[exact S|]. destruct S as (_ & Hh & (W1 & W2) & _). exact (lin3w16_fold.mark_room n i _ _ _ Kz (conj (le_n _) (le_S _ _ (le_n _))) Hh W1 W2).
Qed.
Theorem stop_one n0 i : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=i+6 -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 (lin3y03_num.tailStop k CrossOne \/ lin3y03_num.tailStop k CrossThree \/ lin3v04_band.fullBand k q) ->
 exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeAt n i M fr qe h.
Proof.
 intros n k q Kz P64 R SP. assert (K:6<=k) by (clear - Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt.
 destruct (regular_route n0 i Kz R) as (RT & M & RG & Sz). fold n in RT,RG,Sz. fold k in Sz. fold q in Sz.
 assert (Rg:forall mode,lin3e787_stop.chooseStop k q=mode -> lin3f01_guard.tailArith k q mode -> lin3f01_site.roomGuard n q mode).
 { intros mode St Ar. apply lin3f01_site.guard_room. pose proof (lin3f03_guard.last_four n K) as Tg. cbv zeta in Tg. fold k q in Tg. rewrite St in Tg. exact (Tg (lin3f03_guard.arith_four k q _ Ar)). }
 assert (F0:lin3f27_link.FE<>lin3f27_link.FV) by discriminate.
 pose proof (lin3v08_fold.pk_low n) as P. fold k in P.
 destruct SP as [(St & Ar)|Older];do 4 eexists.
 - set (f:=lastSide (rt_f RT) (turnsLeft (S n) (18+4*q+0))). destruct (Sz (lin3i39_rows.entryFront f) 0 7 ltac:(destruct f;discriminate) ltac:(clear;
   lia) ltac:(clear - P;lia)) as (S & L). split;[|exact S].
   exact (read_one n _ _ _ _ K St (Rg _ St Ar) (one_stop n RT M RG K Lq St Ar L)).
 - set (f:=lastSide (rt_f RT) (turnsLeft (S n) (18+4*q+2))).
   destruct (Sz (if f then lin3f27_link.FE else lin3f27_link.F1) 2 (2*PK k+(if f then 13 else 14)) ltac:(destruct f;discriminate) ltac:(clear;
   lia) ltac:(clear - P;destruct f;lia)) as (S & _).
   destruct (Sz _ 2 (2*PK k+14) F0 ltac:(clear;lia) ltac:(clear - P;lia)) as (_ & L). split;[|exact S].
   destruct Older as [(St & Ar)|St].
   + exact (read_one n _ _ _ _ K St (Rg _ St Ar) (older_stop n RT M RG K Lq _ (or_introl eq_refl) (fun s mm=>lin3v16_threes.three_price n q s mm K eq_refl St)
     (fun g=>lin3v16_three.three_series n q g Room Cnt St Ar) L)).
   + exact (merge_stop n RT M RG K Lq St L).
Qed.
End lin3xs4_stop.

Module lin3xt2_prod.
Import lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e504_hist
 lin3e716_iter.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation FV := lin3f27_link.FV.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation siteR := lin3xs4_stop.siteR.
Local Opaque rootDate rearAfter upperP lastTurn.
Record rootG := mkG { gU:nat; gH:nat; gB:list run->list run; gF:lin3f27_link.front }.
Section Product.
Variable (n0:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Definition rearG (R:rootG) (B:list run) : list run := rearAfter d r (gU R) (gH R) (S (q-gU R)) (gB R B).
Definition walkB (R:rootG) : nat := (S (S q)-C)*(P+3)+gU R+3*P+12.
Definition WalkG (R:rootG) : Prop :=
 C<=gU R<=S C /\
 forall mm,S q<=mm<=S (S q) -> lin3xf5_scan.lastFits d r (mm-1) ->
 forall fr y s,fr<>FV -> Pnx P+39<=y -> y+walkB R+P+6<=limit P ->
 lin3i47_metfront.frontR 9 P fr (y+savedCount d r (gU R) (gH R) (mm-gU R)) s ->
 exists o l e y',lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (gF R,3) y' e /\
 y<=y'+1 /\ y'<=y+walkB R /\ y+(mm-gU R)*(P+3)<=y'+1 /\
 forall X,den (rearAfter d r (gU R) (gH R) (mm-gU R) (gB R X)) 0inf=o (den X 0inf).
Definition RootLawB (R:rootG) : Prop := forall B c,lin3e787_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ siteR n (rearG R B) dst.

(* The same root works at both possible return dates. Starting at C+1
   leaves the cost of one more pass available for the bottom word. *)
Theorem walk_seed u h B f gr :
 6<=k -> 2*(8*k+64)<=C -> u=C /\ gr<=3*P+10 \/ u=S C /\ gr<=4*P+13 ->
 h<=u -> lin3v13_root.ready k u h ->
 (forall y s,Pnx P+36<=y -> y+4*P+13<=limit P -> lin3v13_scan.endsAt 9 P y s ->
  exists o l e,lin3i03_meter.StepM s o l e /\ lin3i42_link.stateG 10 (Pnx P) (f,3) (y+gr) e /\
  forall X,den (B X) 0inf=o (den X 0inf)) ->
 WalkG (mkG u h B f).
Proof.
 intros K Big Cs Hh (Tags & Keep) Rd. pose proof (proj1 (lin3f18_sweep.root_before k K)) as Late.
 assert (U:C<=u<=S C) by lia. split;[exact U|].
 unfold walkB. cbn [gU gH gB gF]. intros mm Mm Last fr y s Nf Lo Hi (b & Fs).
 destruct (lin3xf5_scan.root_through k r u h mm ltac:(lia) ltac:(lia) ltac:(lia)
   (lin3i49_form.plain_root k (lin3r_rules.le_4_6 _ K)) Keep Tags Last) as (Ok & Gd & _).
 set (t:=mm-u) in *. assert (Hp:P<=Pnx P /\ 40<=Pnx P)
   by (pose proof (eq_refl:P=Pnx (PK k)) as Pe;unfold Pnx in *;lia).
 pose proof (Nat.mul_le_mono_r t (S (S q)-C) (P+3) ltac:(lia)) as W0.
 assert (W:t*(P+3)+h+gr<=(S (S q)-C)*(P+3)+u+3*P+12).
 { destruct Cs as [(E & G)|(E & G)].
   - lia.
   - pose proof (Nat.mul_le_mono_r (S t) (S (S q)-C) (P+3) ltac:(lia)) as B1.
     rewrite Nat.mul_succ_l in B1. lia. }
 destruct (lin3v13_scan.rewind_read d r u h t 9 fr y b s B gr (lin3i42_link.stateG 10 (Pnx P) (f,3))
   ltac:(lia) ltac:(unfold lin3f10_guard.rOK;lia) Ok Nf Gd ltac:(lia) ltac:(change (dP d) with P;lia) Fs)
   as (o & l & e & y' & Run & M & W1 & W2 & D).
 { change (dP d) with P. intros e En.
   exact (lin3v13_scan.at_size _ _ _ _ _ (Rd (y+t*(P+3)+h) e ltac:(lia) ltac:(lia) En)). }
 change (dP d) with P in W1,W2. exists o,l,e,y'.
 split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|exact D].
Qed.

End Product.
End lin3xt2_prod.

Module lin3xt2_site.
(* The root row with the lean rear behind it, from the root date on to the stop site (left_shift, left_site). *)
(* the root row from date S C on, C the root date of any parity, once the contact at C has left the rear B behind the marker markerAt 2 C = (C+1)/2:
   at an even date that marker is C/2 = S C/2, at an odd date it is markerAt 2 (S C). The run ends in the stop site lin3xs4_stop.siteR. *)
Import lin3e221_loop lin3r_rules lin3e504_hist lin3e257_measured lin3e671_law lin3e669_entry lin3e259_index lin3e716_rear lin3e716_iter lin3e700_space
 lin3e699_guard lin3e699_bound lin3e787_shift lin3e787_stop lin3e787_site lin3e696_room.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3h15_e504_hist.due rootDate lastTurn rearAfter beforeShift.
Definition leanRearR k (B:list lin3b2_rle.run) :=
 let C:=S (rootDate k) in
 rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 (rootDate k)) (S (lastTurn k-C)) B.
Definition leftAt n (B:list lin3b2_rle.run) dst :=
 let k:=level n in let C:=S (rootDate k) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 exists R w,onRoot n R C w dst /\ kept d r C (markerAt 2 (rootDate k)) R w B.
Theorem left_shift n B c :
 let k:=level n in let q:=lastTurn k in
 6<=k -> leftAt n B c ->
 exists dst,c -[tm]->+ dst /\ beforeShift n q (leanRearR k B) dst.
Proof.
 intros k q K (R & w0 & Start & Old). fold k in Start,Old. set (C:=rootDate k) in *.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (m:=markerAt 2 C) in *.
 pose proof (root_date k (lin3r_rules.le_4_6 _ K)) as F. fold C in F. pose proof (lin3x05_site.next_any k C (lin3r_rules.le_4_6 _ K) F) as Ready. cbv zeta in Ready. fold d r m in Ready.
 pose proof (room_past k C K F). pose proof (proj1 (turn_spec k K)).
 assert (D:S C<=q) by (unfold q;lia).
 exact (visits_to_shift n (S C) m B R w0 c K D Ready Start Old).
Qed.
Theorem left_site n B c :
 let k:=level n in 6<=k -> leftAt n B c -> exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (leanRearR k B) dst.
Proof.
 intros k K A1. destruct (left_shift n B c K A1) as (mid & R2 & At).
 pose proof (room_to_cross n K) as Room. pose proof (stop_exact k _ K eq_refl) as Which.
 destruct (select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ R2 P)|exact (conj Which End)].
Qed.
End lin3xt2_site.

Module lin3xu3_back.
Import Individual62 lin3e20_zone lin3e105_skel lin3e93_sweep lin3e774_residue.
Lemma value_zero d r C : lin3e41_tow.LvD d -> lin3e573_order.valueAt d r C 0=lin3e570_row.rowIn d r C.
Proof. intro D. unfold lin3e573_order.valueAt,lin3e530_ledger.passAt. rewrite lin3e567_order.marker_zero by exact (proj1 (proj2 D)). reflexivity. Qed.
(* a fee that holds the frozen child word with room to spare: true of every fee without an older word behind it *)
Local Opaque p4 lin3e573_order.valueAt.
Definition fullFee P (g:N) : Prop := (446*(scale P*scale P)<=Z.of_N g<=64*p4 (Pnx P))%Z /\ rN g=3.
End lin3xu3_back.

Module lin3xv7_root.
(* The numbers of the root and of its ladder tape on rung j, and the terms of a reading: readP h mg P B f gr, readX (the same at a level), oddEnd, endF, endG. *)
(* The root's numbers, with no price band. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e223_place lin3e671_law lin3e714_train lin3b1_jump lin3e9_inv lin3e259_index
 lin3e774_residue.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation contact := lin3x05_guard.contact.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Opaque rootDate lin3e93_sweep.p4.
Lemma root_nums k : 6<=k -> rootDate k mod 2=1 -> let P:=upperP k in
 lin3e38_sz.RegSz P /\ lin3e39_sz.ChSz P /\ P mod 4=0 /\ (contact k mod 4=3 /\ 0<=contact k)%Z.
Proof.
 intros K Odd P. pose proof (root_date k (lin3r_rules.le_4_6 _ K)) as F. pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with P in Rg.
 destruct (lin3e669_origin.bottom_ready k (lin3r_rules.le_4_6 _ K)) as [V _].
 pose proof (lin3e669_align.floor_value _ _ (rootDate k) (markerAt 2 (rootDate k)) V ltac:(unfold markerAt;pose proof (Nat.Div0.mul_div_le (rootDate k+1) 2);lia)) as A0.
 change (lin3e38_fin.lo2K k<=contact k)%Z in A0. unfold lin3e38_fin.lo2K in A0.
 split;[exact Rg|]. split;[exact (lin3e39_sz.chPL k 1 ltac:(lia))|]. split.
 { apply Nat.Lcm0.mod_divide. exists (lin3e35_kap.PK k+2). unfold P,upperP,Pnx. lia. }
 split;[|(clear - A0;lia)].
 pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res. change (contact k mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k)%Z in Res.
 pose proof (lin3e38_win.c2K_m4 k ltac:(lia)) as M3. rewrite <-Res in M3.
 pose proof (Z.div_mod (contact k) (lin3e9_inv.mZ (k+5)) ltac:(unfold lin3e9_inv.mZ;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (k+5))) ltac:(lia) ltac:(lia));lia)) as D.
 assert (E:exists e,lin3e9_inv.mZ (k+5)=(4*e)%Z) by (exists (4^Z.of_nat (k+5))%Z;unfold lin3e9_inv.mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 destruct E as (e & E). rewrite E in D,M3. revert D M3. generalize (contact k mod (4*e))%Z (contact k/(4*e))%Z. clear. intros. lia.
Qed.
Local Opaque upperP.
Lemma p4_scale P : (p4 P=scale P)%Z. Proof. rewrite lin3e93_sweep.p4_eq. reflexivity. Qed.

(* readP x mg P B f gr : the register (digit x) in front of the rear B at the place P leaves it with front f and size + gr. x = 1 is the register of pinch, fold and line, x = 0 the child's. *)
Local Notation digit := lin3xu3_core.digit.
Definition readP x mg P (B:list run->list run) (f:lin3f27_link.front) gr : Prop :=
 forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) (lin3f27_link.fK f) (digit f x) (y+gr) 3 e /\ forall X,den (B X) 0inf=o (den X 0inf).
Definition readX x mg k := readP x mg (upperP k).
Lemma rok_nine : lin3f10_guard.rOK 9 /\ lin3f10_guard.rOK (9+1).
Proof. unfold lin3f10_guard.rOK. lia. Qed.
(* The slot of an odd date: a full fee g alone, or the train cost g of two early prices with the older word b. slotEnd is what a reading asks of it. *)
Definition oddEnd P (g:N) (b:option N) : Prop := match b with
 | None => lin3xu3_back.fullFee P g
 | Some gf => exists v1 v2,g=lin3e271_full.train_cost P v1 v2 /\ lin3e722_price.earlyPrice P v1 /\ lin3e722_price.earlyPrice P v2 /\ lin3h97_link.pairOK P g gf end.
Definition slotEnd P (g:N) (b:option N) : Prop := match b with None => rN g=3 | Some gf => rN g=1 /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Lemma end_fit P g b : lin3e38_sz.RegSz P -> oddEnd P g b -> (p4 P<=Z.of_N g<=64*p4 (Pnx P))%Z /\ slotEnd P g b.
Proof.
 intro R. pose proof (lin3e38_sz.A_big P R) as Bg. destruct b as [gf|];cbn [oddEnd slotEnd].
 - intros (v1 & v2 & _ & _ & _ & (((Ya & Yb) & Yr) & Pb & _ & Rb)). split;[lia|exact (conj Yr (conj Pb Rb))].
 - intros ((Fl & Fu) & Fr). split;[|exact Fr]. split;[|exact Fu]. rewrite (p4_scale P). change (4^Z.of_nat P)%Z with (scale P) in Bg. clear - Bg Fl;nia.
Qed.
Definition endF (b:option N) : lin3f27_link.front := match b with None => F1 | Some _ => lin3f27_link.FV end.
Definition endG x P (b:option N) : nat := match b with None => 2*P+(6+x) | Some _ => 4*P+13 end.
(* Root visits keep exact growth. A row needs just the common upper bound. *)
Lemma read_bound x mg P B b : x<=1 -> readP x mg P B (endF b) (endG x P b) ->
 lin3xu3_core.eRead x P mg (endF b) B.
Proof.
 intros H R. apply (lin3xu3_core.exact_read _ x (endG x P b));[destruct b;cbn [endG];lia|exact R].
Qed.
End lin3xv7_root.

Module lin3e768_prior.
Import lin3e41_tow lin3e42_fast lin3e570_row lin3e525_tick lin3e288_reserve lin3e230_cost lin3e288_class lin3e565_seed lin3e570_block lin3e565_tail
 lin3e729_caller lin3e583_block lin3e549_fee lin3e566_stream lin3e566_core lin3e570_slots.
Local Opaque rowPrice rowGap feeAt.
Definition threePaid d r h :=
 forall u,localDate (S h)<=u<localDate (S h)+3 -> rowFund d r u.
Lemma extend_ready d r h :
 let u:=localDate (S h) in
 RegA (dP d) -> routePaid d r h -> threePaid d r h ->
 (0<=rowPrice d r (u+3))%Z ->
 rowReady d r h /\ (0<=thirdGap (dP d) (savedAt d r u (rowGap d r h)))%Z.
Proof.
 intros u R A F X. pose proof (route_lv _ _ _ A) as D.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (route_rich _ _ _ R A) as G.
 unfold threePaid in F. fold u in F.
 pose proof (proj1 (price_bounds _ _ _ (F u ltac:(lia)))) as P0.
 pose proof (price_bounds _ _ _ (F (S u) ltac:(lia))) as P1.
 pose proof (proj1 (price_bounds _ _ _ (F (S (S u)) ltac:(lia)))) as P2.
 split.
 - split;[exact D|]. split;[exact R|]. split;[exact (route_prices _ _ _ A)|].
   rewrite <-step_core by exact L. split;[|exact G].
   destruct (row_diagonal d r (S h) L) as (B & C & E & H).
   unfold payable4. cbv zeta. rewrite <-B,<-C,<-E,<-H.
   exact (conj P0 (conj P1 (conj P2 X))).
 - unfold savedAt. apply rich_gap;[exact R|exact G|exact P0|].
   pose proof (max_width _ D). lia.
Qed.
Lemma date_three h : thirdDate h=localDate (S h).
Proof. unfold thirdDate,localDate. lia. Qed.
Lemma phase_three d r y :
 let h:=thirdLength y in let u:=thirdDate h in
 y=u+3 ->
 returnFields d r y=((u+3)/2,sixGap (dP d),Some (feeAt d r u),Some (savedAt d r u (rowGap d r h))).
Proof.
 intros h u H. unfold returnFields. cbv zeta. fold h u.
 replace (y-u) with 3 by lia. apply odd_slots.
 unfold u,thirdDate. rewrite Nat.add_mod by lia.
 replace (4*h) with (2*h*2) by lia. rewrite Nat.mod_mul by lia. reflexivity.
Qed.
End lin3e768_prior.

Module lin3xt2_even.
(* The middle fee is far above KR + toll. *)
Import Individual62 lin3r_rules lin3e9_unit lin3e35_kap lin3e227_upper.
Local Opaque tollL KR lin3e735_fee.middleFee.
Lemma middle_big P v : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P v -> (KR P+tollL P<=Z.of_N (lin3e735_fee.middleFee P v))%Z.
Proof.
 intros R (B & _ & _). pose proof (proj1 R) as H. pose proof (lin3e722_cap.og_full P R) as O. cbv zeta in O.
 pose proof (lin3e38_sz.KR_R _ H) as K1. pose proof (lin3e38_sz.UK_R _ H) as U1. pose proof (lin3e38_sz.L_A _ H) as L1.
Local Transparent lin3e735_fee.middleFee tollL.
unfold tollL. unfold lin3e735_fee.middleFee. rewrite Z2N.id by nia. nia.
Qed.
Local Opaque lin3e735_fee.middleFee tollL.
End lin3xt2_even.

Module lin3xv4_visit.
(* The visit changes the first gap. The fee, word and upper rows remain intact. *)
Import lin3e41_tow lin3e318_three lin3e323_base lin3e525_tick lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e672_lean
 lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3r_rules lin3b2_rle lin3e20_zone lin3e227_upper lin3e9_unit lin3e695_edge lin3e257_budget
 lin3e594_pass lin3e664_solid.
Definition leanSlot (d:ldat) (x:Z) (v:fields) (T:list run) : list run := let P:=dP d in let '(_,G,a,b):=v in
 trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G (fall d x) a b T).
Definition lean_room P (x:Z) (G:N) : Prop := (4096<=G)%N /\ (KR P+tollL P<=Z.of_N G)%Z \/ G=sixGap P /\ 976<=P /\ (lin3xe3_num.overrun P x<=0)%Z.
(* At an odd date this is the rear of lin3e766_turn. *)
Local Transparent valueAt.
Theorem lean_turn d r u j G a b T :
 let P:=dP d in let h:=u/2 in let x:=valueAt d r u h in
 viable d r -> rapid d -> durable d r u -> linedUp d -> markedFrom d r u -> intact d r u h -> lean_room P x G -> (AP P<x<tollL P)%Z ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[G],a,b)] T w Y /\ kept d r (S u) h Y w (leanSlot d x (j,G,a,b) T).
Proof.
 intros P h x V A Long Line Dig Old Room E.
 assert (U:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 destruct (lin3e664_prefix.usable d r u V) as (M & Next & Bounds).
 assert (Eq:wideMarker d r u=h).
 { destruct (lt_dec (wideMarker d r u) h) as [J|J];[|unfold h in *;lia].
   pose proof (proj1 (first_iff d r u V A) (or_introl J)) as W. change (tollL P<=x)%Z in W. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:paidSteps d r u h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - exact (Long u i (le_n _) (Nat.lt_le_incl _ _ J) (Bounds i J)). }
 pose proof (proj2 (aligned_drop d x Line (Dig u h (le_n _) (le_n _)) E)) as Drop.
 exists (afterLean d r u h),(lin3xt2_walk.leanRearG P x G (fall d x) a b T). split.
 - destruct Room as [(Mn & Rm)|(-> & Big & Ov)].
   + exact (lin3xt2_walk.slot_leanG d r u h (fall d x) G a b T V Mn Rm U Old Paid E Drop).
   + exact (lin3exi_walk.slot_leanU d r u h (fall d x) a b T V Big U Old Paid E Ov Drop).
 - split;[exact Next|]. unfold afterLean. cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity.
Qed.
End lin3xv4_visit.

Module lin3xv7_three.
(* The ladder's root part at C = 3 mod 4. The tape is that of C = 1, but the row's older frozen word (size 2P + 3) stands behind, so the pass goes on
   through it and leaves on KV (front FV), growth 4P + 13.
   three_room: the rest of the fee holds the rung's word when the lowered charge A' (= A on rung 0, A - 8 X on rung 1) has 150 A' <= 3999 X. This is so
   on rung 0 up to 399.9 X and for every contact x <= AP on rung 1. *)
Import Individual62 lin3r_rules lin3e9_unit lin3e35_kap lin3b1_jump lin3e35_hcr lin3e227_upper lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core
 lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation bnE := lin3v07_zero.bnE.
Local Opaque tollL AP KR shortCost LpN.
Lemma seek_top n T v : let '(u,Y,_):=lin3e775_clock.seek n T v in (u=n)%nat -> Y=T.
Proof.
 destruct n as [|n];cbn [lin3e775_clock.seek];[reflexivity|]. destruct (Z.ltb_spec T 0);[reflexivity|].
 pose proof (lin3xu2_seed.seek_le n (4*T-2*scale (S n)) (v+3*T)) as L. destruct (lin3e775_clock.seek n (4*T-2*scale (S n)) (v+3*T)) as [[u Y] w]. cbn [fst] in L. lia.
Qed.
(* the rest of the root's fee f at C = 3 holds the frozen word of rung 0 *)
Theorem three_room P b c y n T : lin3e42_fast.RegA P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> y mod 4=3 -> 0<=y ->
 352*scale P<15*lin3e772_index.chargeAt P y -> 150*lin3e772_index.chargeAt P y<=3999*scale P ->
 (n,T)=fst (lin3e775_law.priceSeek P y) -> lin3xu3_num.stopAt P n T ->
 lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung (lin3e271_full.train_cost P b c) (P+(P-n)) n T) 1.
Proof.
 intros RA Ch M4 Eb Ec Y3 Y0 Lo Hi Sk (S1 & S2 & S3 & S4). pose proof (proj1 RA) as R.
 destruct (lin3e724_tok.gold P b c RA M4 Eb Ec) as (Fe & F1). unfold lin3e229_hit.hitCost in Fe.
 pose proof (lin3e722_place.good_fee P b c RA M4 Eb Ec) as (Fu & _). change (Z.to_N _) with (lin3e271_full.train_cost P b c) in Fu.
 set (f:=lin3e271_full.train_cost P b c) in *.
 pose proof (lin3e38_sz.A_big P R) as Bg. pose proof (lin3e38_sz.n_A P R) as NA. pose proof (lin3e38_sz.L_A P R) as LA.
 pose proof (lin3e38_sz.KR_R P R) as KE. pose proof (lin3e38_sz.UK_R P R) as TE. pose proof (lin3e38_lvk.OG_R P R) as OG. pose proof (proj1 R) as P0.
 assert (TE':tollL P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact TE.
 pose proof (lin3xu3_num.need_form P R Ch) as Nd. change (4^Z.of_nat P) with (scale P) in *.
 assert (Sw:lin3e777_child.switchBand P y) by (unfold lin3e777_child.switchBand;lia).
 destruct (lin3e775_law.priceSeek P y) as [[u Y] w] eqn:E. cbn [fst] in Sk. injection Sk as <- <-.
 destruct (lin3xu3_num.back_marks P y n T w R Ch M4 Y3 Y0 Lo Sw E (conj S1 (conj S2 (conj S3 S4)))) as (_ & Cb & C4 & Cf).
 set (cost:=shortCost (P+(P-n)) n T) in *. set (bn:=Z.of_N (bnE (2*P+2))) in *. set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;(clear - Bg X;lia)).
 assert (Key:15*cost<=1533*(X*X)).
 { rewrite Cf. pose proof (scale_pos n) as N0. destruct (Nat.eq_dec n P) as [En|En].
   - pose proof (seek_top P (lin3e775_seed.lowStart P y) (KR P-3*y+6)) as Tp. unfold lin3e775_law.priceSeek in E. rewrite E in Tp. specialize (Tp En). subst n. fold X. unfold lin3e775_seed.lowStart in Tp. fold X in Tp.
     assert (B:X*(100*(-T))<=X*(266*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - Bg Hi LA Tp X;lia)). replace (X*(100*(-T))) with (100*(X*(-T))) in B by ring. replace (X*(266*X)) with (266*(X*X)) in B by ring. clear - B Bg C4 Cf LA NA Nd Tp X XX bn cost;lia.
   - assert (S5:4*scale n<=X) by (unfold X;rewrite <-scaleS;unfold scale;apply Z.pow_le_mono_r;clear - S1 En;lia). set (s:=scale n) in *.
     assert (B:s*(-T)<=s*(8*s)) by (apply Z.mul_le_mono_nonneg_l;(clear - N0 S4 s;lia)). replace (s*(8*s)) with (8*(s*s)) in B by ring.
     assert (B2:(4*s)*(4*s)<=X*X) by (apply Z.mul_le_mono_nonneg;(clear - En N0 S1 S3 S5 X s;lia)). replace ((4*s)*(4*s)) with (16*(s*s)) in B2 by ring. clear - B B2 Bg C4 Cf En Hi Lo NA Nd S1 X XX bn cost s;lia. }
 assert (B0:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;[lia|exact (proj1 Eb)]). pose proof (proj1 Ec) as C0.
 pose proof (N2Z.is_nonneg (bnE (2*P+2))) as Bp. fold bn in Bp.
 assert (Fit:X<=Z.of_N f-4-cost-bn) by (clear - B0 Bg C0 C4 Cf F1 Fe KE Key LA Nd OG P0 S1 S2 TE' X XX bn cost f;lia).
 assert (Rv:Z.of_N (lin3xv7_num.restRung f (P+(P-n)) n T)=Z.of_N f-4-cost) by (unfold lin3xv7_num.restRung;fold cost;apply Z2N.id;lia).
 assert (Le:(bnE (2*P+2)<=lin3xv7_num.restRung f (P+(P-n)) n T)%N) by (apply N2Z.inj_le;rewrite Rv;fold bn;(clear - B0 Bg C0 C4 Cf F1 Fe Fit KE Key LA Nd OG P0 S1 S2 TE' X bn cost f;lia)).
 split;[exact Le|]. split.
 - apply (lin3xu3_num.rN_of _ 1%nat ltac:(lia)). rewrite (N2Z.inj_sub _ _ Le),Rv. fold bn. change (Z.of_nat 1) with 1.
   assert (Md:exists z,Z.of_nat P=4*z). { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z Ez]. exists (Z.of_nat z). clear - Ez;lia. }
   destruct Md as [z Md]. clear - F1 C4 Nd Md. lia.
 - rewrite (N2Z.inj_sub _ _ Le),Rv. fold bn. rewrite lin3xv7_root.p4_scale. fold X. clear - B0 Bg C0 C4 Cb Cf F1 Fe Fit Fu KE LA Nd OG TE' X XX bn cost f;lia.
Qed.
(* the price band of a rung for a contact in the slot marker *)
Lemma rung_low P j x : lin3e38_sz.RegSz P -> (j<P)%nat -> x mod 4=3 -> x<=AP P -> onStrip P j x -> (1<=j)%nat -> 150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P.
Proof.
 intros R J X3 Cap On J1. destruct (lin3xv7_num.lowered_band P j x J X3 On) as (_ & _ & _ & E).
 pose proof (lin3e38_sz.AP_R P R) as AE. pose proof (lin3e38_sz.L_A P R) as LA. change (4^Z.of_nat P) with (scale P) in LA.
 pose proof (lin3xu9_mark.scale_mono (S P-j) P ltac:(lia)) as M. rewrite scaleS in E. unfold lin3e772_index.chargeAt. lia.
Qed.
Local Open Scope nat_scope.
End lin3xv7_three.

Module lin3xw3_fall.
(* A register that fell j times, read by the next one.  One statement for every price: the visit has left the labels ls, v and the child (q,n,T) (lin3xu2_core.fallsTo); nothing is asked of the way they were made.
   fallen    : the premises: sizes, the strip j of the price x, the labels at least 4^f + 2, f any floor index (lin3xx3_fit.floorOK)
   fall_facts: the marks fit, the token is 0 mod 4, the bill is at most 274 X^2 and 0 mod 4;   fall_two, fall_zero: the rest of the fee holds the word (date 2 mod 4, date 0 mod 4)
   fall_read : the reading at either head digit;   fall_slot : the whole slot with its older word *)
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e714_train lin3b1_jump lin3e35_hcr lin3xv7_num lin3e774_residue lin3e775_walk
 lin3xu2_core lin3xu2_row.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation limit := lin3e714_train.limit.
Local Opaque lin3e93_sweep.p4 shortCost shortToken LpN.
Definition roomT P (n:nat) (T:Z) (g:N) (r:nat) : Prop := lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
Definition feeRoom P (n:nat) (T:Z) (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => roomT P n T g 3
 | Some gf => roomT P n T g 1 /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3%nat end.
Definition frontD (b:option N) : lin3f27_link.front := match b with None => lin3f27_link.F1 | Some _ => lin3f27_link.FV end.
Definition fallen P f j x ls q n T v : Prop :=
 (RegSz P /\ ChSz P /\ (P mod 4=0)%nat /\ x mod 4=3) /\ ((j<P)%nat /\ (j+f<=P)%nat /\ lin3xx3_fit.floorOK P f) /\ onStrip P j x /\
 fallsTo P j x ls q n T v /\ (P<=2*n+3)%nat /\ Forall (fun m=>p4 f+2<=m<=64*p4 (Pnx P)) (List.app ls [v]).
Lemma lowered_pos P j x : RegSz P -> (j<P)%nat -> x mod 4=3 -> onStrip P j x -> 0<=lowered P j x.
Proof.
 intros Rg J X3 On. destruct (lin3xv7_num.lowered_band P j x J X3 On) as (_ & LoY & _).
 pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P) with (scale P) in NA,Bg. unfold lin3e772_index.chargeAt in LoY. lia.
Qed.
(* the label of the last register is above the floor *)
Lemma floor_label P f j : (j+f<=P)%nat -> p4 f+2<=6*Z.of_N (LpN (P-j))+2.
Proof.
 intro J. pose proof (lin3e35_hcr.pow4_L (P-j)) as E. rewrite <-lin3e93_sweep.p4_eq,lin3e105_skel.p4S' in E.
 pose proof (lin3x11_debris.p4_mono f (P-j) ltac:(lia)) as M2. pose proof (lin3f27_link.p4_nonneg (P-j)). pose proof (lin3e35_kap.LpN_lin (P-j)). lia.
Qed.
Section Fall.
Variables (P f j:nat) (x:Z) (ls:list Z) (q n:nat) (T v:Z).
Hypothesis H : fallen P f j x ls q n T v.
Local Notation marks := (List.map (fun m=>Z.to_N (m-2)) (List.app ls [v])).
Local Notation back g R := (trailRuns (dropped (List.app ls [v]) (shortToken q n T)) (shortTape g R q n T)).
Theorem fall_facts :
 length ls=j /\ (1<=n<=P)%nat /\ q=(P-j+(P-n))%nat /\ Forall (lin3xx3_fit.fitF P f) marks /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0%nat /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0 /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P j x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 destruct H as ((Rg & Ch & M4 & X3) & (J & J2 & Fo) & On & Fl & Nl & All). pose proof Fl as (Len & _ & _ & N & Q & _ & Sk).
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 destruct (lin3xv7_num.rung_token P j x n T ls q v Rg Ch M4 J (lowered_pos P j x Rg J X3 On) X3 On Fl Nl) as ((R0 & Tk) & Cb & C4).
 split;[exact Len|]. split;[exact N|]. split;[lia|]. split;[|split;[unfold lin3xx3_fit.fitF;lia|split;[exact R0|split;[exact Cb|split;[exact C4|split;[exact Sk|exact (lin3xv7_num.lowered_stop P j x n T ls q v ltac:(lia) J X3 On Fl Nl)]]]]]].
 rewrite Forall_map. eapply Forall_impl;[|exact All]. intros m Hm. unfold lin3xx3_fit.fitF. cbv beta in Hm. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg f);lia). lia.
Qed.
Theorem fall_two g : 446*(scale P*scale P)<=Z.of_N g -> Z.of_N g<=64*p4 (Pnx P) -> rN g=3%nat -> roomT P n T g 3.
Proof.
 intros Fl Fu Fr. destruct fall_facts as (_ & _ & _ & _ & _ & _ & Cb & C4 & _). destruct H as ((Rg & Ch & M4 & _) & _).
 exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr Cb C4).
Qed.
Theorem fall_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> 150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P -> roomT P n T (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec Xl. destruct fall_facts as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St). destruct H as ((Rg & Ch & M4 & X3) & (J & _) & On & _).
 destruct (lin3xv7_num.lowered_band P j x J X3 On) as (Y3 & LoY & _).
 exact (lin3xv7_three.three_room P b c _ n T RA Ch M4 Eb Ec Y3 (lowered_pos P j x Rg J X3 On) LoY Xl Sk St).
Qed.
Local Open Scope nat_scope.
Theorem fall_read x0 mg g r y s : x0<=1 -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> roomT P n T g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (back g R) 0inf=o (den R 0inf).
Proof.
 intros X01 R4 Gu Rm R0 R1 Y Lim Fr. destruct fall_facts as (Len & N & Q & All & Tk & T0 & Cb & _). destruct H as ((Rg & _) & (J & J2 & Fo) & _). pose proof (proj1 Rg) as Big.
 refine (lin3xx3_fit.tape_read x0 mg P f j (List.app ls [v]) q n T g r y s X01 Fo J2 ltac:(rewrite length_app;cbn [length];lia) N Q All Tk T0 _ R0 R1 Y ltac:(lia) Fr).
 rewrite Q. exact (lin3xx3_fit.room_thin P f _ _ r Fo (lin3xv7_num.rung_rest P j n T g r ltac:(lia) J N R4 Gu (proj1 Cb) Rm)).
Qed.
Theorem fall_slot x0 mg g b : x0<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> feeRoom P n T g b -> lin3xv7_root.readP x0 mg P (fun R=>back g (runsB P b R)) (lin3xv7_root.endF b) (lin3xv7_root.endG x0 P b).
Proof.
 intros X01 R0 R1 (Gu & Rd). pose proof H as ((Rg & Ch & M4 & _) & _). pose proof (proj1 Rg) as Big. destruct b as [gf|];unfold lin3xv7_root.readP;cbn [lin3xv7_root.endF lin3xv7_root.endG].
 - destruct Rd as (Rm & Pb & Rb). intros y s Y Lim Fr. destruct (fall_read x0 mg g 1 y s X01 ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R1;lia).
   destruct (lin3xu3_core.lone_word (mg+1) P (1-x0) (y+2*P+6+x0) e1 gf ltac:(clear;lia) R ltac:(clear - Big;lia) M4 Ch ltac:(clear - Big Y;lia) ltac:(clear - Big Lim X01;lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (lin3i03_meter.vitemVM_ok _ _ _ It))|]. split.
   + replace (1-(1-x0)) with x0 in End by (clear - X01;lia). replace (y+(4*P+13)) with (y+2*P+6+x0+(1-x0)+(2*P+3)+3) by (clear - X01;lia). exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - intros y s Y Lim Fr. destruct (fall_read x0 mg g 3 y s X01 ltac:(clear;lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. replace (y+(2*P+(6+x0))) with (y+2*P+6+x0) by lia. exact M1.
Qed.
End Fall.
End lin3xw3_fall.

Module lin3xw4_visit.
(* A row visited deep: the climber passes the slot marker, lands at size P - 1 and falls into the fee.  Any row, no level.
   deepSlot back : back P x g R is what the visit makes of the slot (six gap, fee g) over R
   deep_turn : any shape `back` that is a walk (deepWalk), so one proof for both shapes:
     strip S i  : highBack P i  (form index i a variable: (512 - 160/4^(i+1)) X < 15 A <= (512 - 40/4^(i+1)) X)
     whole train: leanBack P i  (15 A > 512 X and the train falls whole after i drops: fellAll)
   The visit asks x >= toll P - toll (P-1) + 9 P + 102, that is x >= 8 X + 9 P + 99.  Below that (AP = 8 X - 3 P - 12 up) the landing at size P - 1 does not exist: `sliver`. *)
Import lin3e41_tow lin3e318_three lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e672_lean
 lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3r_rules lin3b2_rle lin3e20_zone lin3e34_tr lin3e227_upper lin3e9_unit lin3e672_budget
 lin3e695_edge lin3e257_budget lin3e729_caller lin3e664_solid.
Local Notation highBack := lin3xu2_row.highBack.
Local Notation leanBack := lin3xu2_row.leanBack.
Local Notation highScan := lin3xu2_row.highScan.
Definition deepSlot (back:nat->Z->N->list run->list run) (d:ldat) (x:Z) (v:fields) (T:list run) : list run := let P:=dP d in let '(_,_,a,b):=v in
 match a with Some g => back P x g (runsB P b T) | None => [] end.
Definition landing P (x:Z) : Prop := (AP P<x<tollL P /\ 9*Z.of_nat P+102<=x-tollL P+tollL (P-1) /\ x-tollL P+tollL (P-1)<=AP (P-1))%Z.
(* ---- any price below the toll: the marker, the scan up to the slot, the turn and the row of visits after it; the two ways past the slot (landing, or price at most AP) are cases *)
Local Transparent valueAt.
Definition deepWalk d r u (back:nat->Z->N->list run->list run) : Prop := forall g R,enoughSlot (dP d) g ->
 walks (dP d) (rowIn d r u) [(passGaps d r u (u/2)++[sixGap (dP d)],Some g,None)] R [(passGaps d r (S u) (u/2),None,None)] (back (dP d) (valueAt d r u (u/2)) g R).
Section Any.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Top : (x<tollL P)%Z.
Lemma half : h<=u. Proof. pose proof (Nat.Div0.mul_div_le u 2). lia. Qed.
Lemma mark_half : wideMarker d r u=h.
Proof.
 destruct (lin3e664_prefix.usable d r u V) as (M & _). destruct (lt_dec (wideMarker d r u) h) as [J|J];[|lia].
 pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as W. change (tollL P<=x)%Z in W. lia.
Qed.
Lemma now_bounds i : i<h -> (dlo d<=valueAt d r u i<=AP P)%Z.
Proof. destruct (lin3e664_prefix.usable d r u V) as (_ & _ & B). rewrite mark_half in B. exact (B i). Qed.
Lemma new_intact : intact d r (S u) h.
Proof. destruct (lin3e664_prefix.usable d r u V) as (_ & N & _). rewrite mark_half in N. exact N. Qed.
Theorem any_scan : durable d r u -> intact d r u h -> 1<=u -> let rs:=saved d r u h in let a:=rowIn d r u in
 (forall v,(dlo d<=v<=AP P)%Z -> (4100<=KR P+4-3*v)%Z) /\ Forall (fun v=>(dlo d<=v<=AP P)%Z) rs /\ Forall (lin3xu2_row.paidAt d) (saved d r (S u) h) /\
 lin3e34_tr.newL P a rs<>[] /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h.
Proof.
 intros Long Old U1 rs a. pose proof V as (D & Rg & Cap & Low). pose proof half as Hu. pose proof D as (_ & _ & _ & LO & _ & Gap0 & _).
 destruct (solid_record d r u h D Old Hu) as [Last Rest]. fold a in Last,Rest.
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,ledger,tagged. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   split;[exact (lin3e669_align.floor_value d r (u-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (u-1) i u i D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) (proj2 (now_bounds i ltac:(lia)))). }
 assert (Gap:forall v,(dlo d<=v<=AP P)%Z -> (4100<=KR P+4-3*v)%Z).
 { intros v Hv. pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. lia. }
 assert (E:List.map lin3e9_inv.gz (passGaps d r u h)=List.map (lin3e8_arith.gOut (KR P)) rs).
 { unfold passGaps,lin3e11_inv.gapsOf. fold rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold lin3e9_inv.gz,lin3e8_arith.gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:lin3e34_tr.newL P a rs=lin3e8_arith.trR (KR P) a (List.map lin3e9_inv.gz (passGaps d r u h))) by (rewrite E;reflexivity).
 assert (LP:lin3e525_tick.lastPaid P a rs=x) by (unfold lin3e525_tick.lastPaid;rewrite NL,lin3e8_arith.trR_last;exact Last).
 assert (RL:removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h).
 { rewrite NL,Rest. unfold saved,ledger,tagged. replace (S u-1) with u by lia. reflexivity. }
 split;[exact Gap|]. split;[exact B|]. split;[|split;[|exact (conj LP RL)]].
 - unfold saved,ledger,tagged. replace (S u-1) with u by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   pose proof (now_bounds i ltac:(lia)) as N0. split;[exact N0|]. exact (Long u i (le_n _) ltac:(lia) N0).
 - rewrite NL. intro Z0. pose proof (lin3e8_arith.trR_length (KR P) (List.map lin3e9_inv.gz (passGaps d r u h)) a) as Len. rewrite Z0 in Len. discriminate.
Qed.
Theorem any_turn back j g b T : deepWalk d r u back -> enoughSlot P g ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,b)] T w Y /\ kept d r (S u) h Y w (deepSlot back d x (j,sixGap P,Some g,b) T).
Proof.
 intros W Fee. exists [(passGaps d r (S u) h,@None N,@None N)],(back P x g (runsB P b T)). split;[exact (W g (runsB P b T) Fee)|]. split;[exact new_intact|reflexivity].
Qed.
End Any.
Lemma even_slot d r u : 9<=u -> u mod 2=0 -> exists j g b,returnFields d r u=(j,sixGap (dP d),Some g,b).
Proof.
 intros U9 E. destruct (lin3e565_tail.third_tail u U9) as (T1 & T2).
 assert (Pu:u=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) \/ u=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)+3).
 { pose proof (Nat.div_mod_eq u 2) as Du. unfold lin3e565_seed.thirdDate in *. lia. }
 destruct Pu as [Pu|Pu];[rewrite (lin3e767_fund.phase_one d r u Pu)|rewrite (lin3e768_prior.phase_three d r u Pu)];do 3 eexists;reflexivity.
Qed.
Section Scan.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Long : durable d r u.
Hypothesis Line : linedUp d.
Hypothesis Dig : markedFrom d r u.
Hypothesis Old : intact d r u h.
Hypothesis U1 : 1<=u.
Hypothesis Hw : dh d<=P-1.
Hypothesis Ld : landing P x.
Theorem row_scan : let rs:=saved d r u h in let a:=rowIn d r u in
 highScan d a rs /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h.
Proof.
 intros rs a. pose proof Ld as ((Pr1 & B0) & Lo & Hi). destruct (any_scan d r u V Rap B0 Long Old U1) as (Gap & B & Pd & _ & LP & RL). fold rs a in B,LP,RL.
 split;[|exact (conj LP RL)]. pose proof V as (D & Rg & _). pose proof (proj1 Rg) as Big. pose proof D as (_ & _ & _ & LO & _).
 pose proof (proj1 (lin3e672_budget.two_landings P Rg)) as AP0. pose proof (proj1 Line) as W.
 pose proof W as (_ & _ & Ud & _). pose proof (lin3e695_drop.digit_bound d W) as Ub.
 pose proof (lin3xu2_inst.high_land d x W ltac:(lia) Hw (Dig u h (le_n _) (le_n _))) as Land. cbv zeta in Land.
 assert (Rz:lin3e15_cross.RangeZG (dcl d) (P-1) (x-tollL P+tollL (P-1))).
 { split.
   - unfold lin3e15_ucls.RloG. lia.
   - pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as A1. pose proof (lin3e17_law.LpN_Z (P-1)) as L1. lia. }
 specialize (Land Rz).
 unfold highScan,lin3xu2_row.highScan. rewrite LP,RL. split;[exact D|]. split;[exact Rg|]. split;[exact Gap|]. split;[exact B|]. split;[exact Pd|]. split;[lia|exact Land].
Qed.
Hypothesis H2 : (2<=dh d).
Theorem strip_walk i : dh d+S i<P -> lin3xu2_seed.windowed P (dh d) x -> lin3xu2_core.onStrip P (S i) x -> deepWalk d r u (fun P=>highBack P i).
Proof.
 intros J W On g R Fee. destruct row_scan as (S0 & LP & RL). pose proof (lin3xu2_row.high_row d (rowIn d r u) (saved d r u h) g R i S0 H2 J) as G. cbv zeta in G. rewrite LP,RL in G. exact (G W On Fee).
Qed.
Theorem train_walk i : dh d+S i<P -> lin3xu2_seed.windowed P (dh d) x -> (512*lin3e774_residue.scale P<15*lin3e772_index.chargeAt P x)%Z ->
 (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH P i x in lin3xu2_core.fellAll q T) -> deepWalk d r u (fun P=>leanBack P i).
Proof.
 intros J W Hi Fell g R Fee. destruct row_scan as (S0 & LP & RL). pose proof (lin3xu2_row.lean_row d (rowIn d r u) (saved d r u h) g R i S0 H2 J) as G. cbv zeta in G. rewrite LP,RL in G. exact (G W Hi Fell).
Qed.
End Scan.
Theorem deep_turn d r u (V:viable d r) (Rap:rapid d) (U1:1<=u) (Hw:dh d<=dP d-1) (Ld:landing (dP d) (valueAt d r u (u/2))) : forall back j g b T,deepWalk d r u back -> enoughSlot (dP d) g ->
 exists w Y,walks (dP d) (rowIn d r u) [(passGaps d r u (u/2)++[sixGap (dP d)],Some g,b)] T w Y /\ kept d r (S u) (u/2) Y w (deepSlot back d (valueAt d r u (u/2)) (j,sixGap (dP d),Some g,b) T).
Proof. exact (any_turn d r u V Rap (proj2 (proj1 Ld))). Qed.
End lin3xw4_visit.

Module lin3xw4_num.
(* The numbers of the deep tape on strip S i, i a variable, X = 4^P.
   strip_price : the charge A of the price on the strip, 352 X < 15 A < 512 X; for the lowered price 15 A <= 382 X.
   high_fallen : the visit leaves a fallen register (lin3xw3_fall.fallen), for any floor f.
   roomFor     : what the next pass asks of the fee g: its rest holds the short word with room to spare, residue r. *)
(* the price of a strip, in X *)
Import Individual62 lin3r_rules lin3e20_zone lin3e35_kap lin3xv7_num lin3e774_residue lin3xu2_core lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque lin3e93_sweep.p4.
Lemma strip_price P i x : (S (S i)<=S P)%nat -> onStrip P (S i) x -> 352*scale P<15*chargeAt P x<512*scale P /\ 15*chargeAt P (lowered P (S i) x)<=382*scale P.
Proof.
 intros J (Lo & Hi). pose proof (raise_closed (S i) P ltac:(lia)) as R1. pose proof (raise_closed (S (S i)) P ltac:(lia)) as R2.
 pose proof (lowered_seed P (S i) x) as E. rewrite (raise_last (S i) P ltac:(lia)),Z.add_assoc,<-E in Hi. rewrite <-E in Lo.
 pose proof (lin3xu9_mark.scale_mono (P-S i) (P-1) ltac:(lia)) as M. assert (E1:scale P=4*scale (P-1)) by (rewrite <-scaleS;f_equal;lia).
 replace (S P-S i)%nat with (S (P-S i)) in R1 by lia. rewrite !scaleS in *.
 replace (S P-S (S i))%nat with (P-S i)%nat in R2 by lia. unfold lin3e775_seed.lowStart in *. lia.
Qed.
Lemma half_floor P : RegSz P -> lin3xx3_fit.floorOK P (P/2).
Proof.
 intro R. pose proof (proj1 R) as Big. pose proof (lin3xw8b_num.F_half P ltac:(lia)) as F. pose proof (Nat.div_mod P 2 ltac:(lia)). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)).
 assert (0<=lin3xw8b_num.thinF P) by (unfold lin3xw8b_num.thinF;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]). unfold lin3xx3_fit.floorOK. lia.
Qed.
(* past AP the visit leaves a fallen register, any floor f *)
Theorem high_fallen P f h i x : RegSz P -> ChSz P -> (P mod 4=0)%nat -> x mod 4=3 -> (2<=h)%nat -> (h+S i<P)%nat -> (S i+f<=P)%nat -> lin3xx3_fit.floorOK P f ->
 windowed P h x -> (exists a b G,highSlot P x a b G) -> onStrip P (S i) x -> let '(ws,(q,n,T,v)):=cascadeH P i x in lin3xw3_fall.fallen P f (S i) x (sixLabel P::ws) q n T v.
Proof.
 intros Rg Ch M4 X3 H2 J J2 Fo W (a & b & G & Sl') On.
 pose proof (proj1 Rg) as Big0. destruct (strip_price P i x ltac:(lia) On) as ((X1 & X2) & Xl).
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P))) by apply lin3xu3_num.pnx_big.
 assert (Sq:1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P)) by (split;nia).
 pose proof (lin3xw3_fall.floor_label P f (S i) J2) as Pw.
 unfold lin3e772_index.chargeAt in X1,X2.
 pose proof (lin3xu9_visit.high_visit _ lin3xu9_res.res_good P h x a b G i (p4 f+2) (64*p4 (Pnx P)) H2 J (lin3xu9_cast.fam_windowed P h x W) Sl' On Pw ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All)).
 split;[exact (conj Rg (conj Ch (conj M4 X3)))|]. split;[split;[lia|exact (conj J2 Fo)]|]. split;[exact On|]. split;[exact Fl|]. split;[exact Nl|].
 cbn [app]. constructor;[|exact All]. unfold sixLabel. lia.
Qed.
Definition roomFor (P i:nat) (x:Z) (g:N) (r:nat) : Prop := let '(_,(_,n,T,_)):=cascadeH P i x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
End lin3xw4_num.

Module lin3xw4_read.
(* deepRead : what is asked of the fee g and of the older word b behind the deep tape of a row on strip S i; frontD : the front the next pass leaves with *)
Import Individual62 lin3r_rules lin3e20_zone lin3e35_kap.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation p4 := lin3e93_sweep.p4.
Local Opaque lin3e93_sweep.p4.
Section Deep.
Variables (P i:nat) (x:Z).
(* the slot: its fee and the older word behind it *)
Definition deepRead (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => lin3xw4_num.roomFor P i x g 3
 | Some gf => lin3xw4_num.roomFor P i x g 1 /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Definition frontD (b:option N) : lin3f27_link.front := match b with None => F1 | Some _ => FV end.
End Deep.
End lin3xw4_read.

Module lin3xx7_strip.
(* An even date whose price is at most AP and above the merge law (15 A > 352 X), any row.
   What the machine does: the contact lands inside the slot marker, the short child does not fit at once, and the visit leaves n+1 markers, a token and the short word of size 2P+3-n (lin3xu2_row.cascadeBack P n), n the strip.
   low_walk : the visit on strip n is a walk of the row (deepWalk);  deep_turn : for any shape with such a walk, one turn. *)
Import lin3e41_tow lin3e318_three lin3e525_tick lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e716_rear lin3e665_align
 lin3r_rules lin3b2_rle lin3e34_tr lin3e227_upper lin3e9_unit lin3e664_solid.
Local Notation deepSlot := lin3xw4_visit.deepSlot.
Local Transparent valueAt.
Section Scan.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Long : durable d r u.
Hypothesis Old : intact d r u h.
Hypothesis U1 : 1<=u.
Hypothesis Hw : dh d<=P-1.
Hypothesis Cap : (x<=AP P)%Z.
Lemma under : (AP P<tollL P)%Z.
Proof. clear -V. pose proof (proj1 (proj2 V)) as Rg. pose proof (lin3h78_wide.ap_form _ Rg). pose proof (lin3h78_wide.toll_form _ Rg). pose proof (lin3w11_rows.size_pow _ (proj1 Rg)). lia. Qed.
Theorem row_scan : let rs:=saved d r u h in let a:=rowIn d r u in
 lin3xd0_row.shortScan d a rs /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h.
Proof.
 intros rs a. destruct (lin3xw4_visit.any_scan d r u V Rap (Z.le_lt_trans _ _ _ Cap under) Long Old U1) as (Gap & B & Pd & Ne & LP & RL). fold rs a in B,Ne,LP,RL.
 split;[|exact (conj LP RL)]. pose proof V as (D & Rg & _). pose proof (Nat.Div0.mul_div_le u 2) as Hu. pose proof D as (_ & _ & _ & LO & _).
 assert (Hh:(dlo d<=x<=AP P)%Z) by (split;[exact (lin3e669_align.floor_value d r u h V ltac:(lia))|exact Cap]).
 split;[exact D|]. split;[exact Rg|]. split;[exact Gap|]. split;[split;[exact B|]|fold P a rs;rewrite LP;lia].
 fold P a rs. rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split;[rewrite RL;exact Pd|].
 constructor;[|constructor]. change (last (lin3e34_tr.newL P a rs) 0%Z) with (lin3e525_tick.lastPaid P a rs). rewrite LP. split;[exact Hh|exact (Long u h (le_n _) ltac:(lia) Hh)].
Qed.
(* the shape is a walk of the row at this date *)
Definition deepWalk (back:nat->Z->N->list run->list run) : Prop := forall g R,enoughSlot P g ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,None)] R [(passGaps d r (S u) h,None,None)] (back P x g R).
Hypothesis H2 : (2<=dh d).
Theorem low_walk i : dh d+i<P -> lin3xu2_seed.windowed P (dh d) x -> lin3xu2_core.onStrip P i x -> deepWalk (fun P=>lin3xu2_row.cascadeBack P i).
Proof.
 intros J W On g R Fee. destruct row_scan as (S0 & LP & RL). pose proof (lin3xu2_row.cascade_row d (rowIn d r u) (saved d r u h) g R i S0 H2 J) as G. cbv zeta in G. rewrite LP,RL in G. exact (G W On Fee).
Qed.
End Scan.
Theorem deep_turn d r u (V:viable d r) (Rap:rapid d) (U1:1<=u) (Hw:dh d<=dP d-1) (Cap:(valueAt d r u (u/2)<=AP (dP d))%Z) : forall back j g b T,deepWalk d r u back -> enoughSlot (dP d) g ->
 exists w Y,walks (dP d) (rowIn d r u) [(passGaps d r u (u/2)++[sixGap (dP d)],Some g,b)] T w Y /\ kept d r (S u) (u/2) Y w (deepSlot back d (valueAt d r u (u/2)) (j,sixGap (dP d),Some g,b) T).
Proof. exact (lin3xw4_visit.any_turn d r u V Rap (Z.le_lt_trans _ _ _ Cap (under d r V))). Qed.
End lin3xx7_strip.

Module lin3xx7_read.
(* The numbers and the reading of the tape cascadeBack P j at any row price at most AP; see lin3xx7_strip.
   low_facts, room_two (fee 3 mod 4), room_zero (fee 1 mod 4, lowered charge at most 26.66 X), read_slot (exact growth, with the older word if present). *)
Import Individual62 lin3r_rules lin3e9_unit lin3e20_zone lin3e35_kap lin3b1_jump lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row
 lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 AP shortCost shortToken.
Section Low.
Variables (P h j:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+j<P)%nat.
Hypothesis J2 : (j<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Cap : (x<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P x e a b.
Hypothesis On : onStrip P j x.
(* up to AP the visit leaves a fallen register *)
Lemma low_fallen : let '(ws,(q,n,T,v)):=cascade P j x in lin3xw3_fall.fallen P (P/2) j x ws q n T v.
Proof.
 destruct Sl as (e & a & b & Sl0). pose proof (Nat.div_mod P 2 ltac:(lia)) as D2. pose proof (lin3xw4_num.half_floor P Rg) as Fo.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 assert (Sq:(1000*scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;clear - Bg;nia).
 pose proof (lin3xw3_fall.floor_label P (P/2) j ltac:(lia)) as Lo.
 pose proof (lin3xu9_visit.slot_visit _ lin3xu9_res.res_good P h x a b e j (p4 (P/2)+2)%Z (64*p4 (Pnx P))%Z Rg ltac:(lia) J (lin3xu9_cast.fam_windowed P h x W) Sl0 On Lo ltac:(lia) ltac:(lia) ltac:(lia)) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & _ & (Nl & _ & _ & All) & _).
 split;[exact (conj Rg (conj Ch (conj M4 X3)))|]. split;[split;[lia|split;[lia|exact Fo]]|]. exact (conj On (conj Fl (conj Nl All))).
Qed.
Theorem low_facts :
 let '(ws,(q,n,T,v)):=cascade P j x in
 length ws=j /\ 1<=n<=P /\ q=P-j+(P-n) /\ Forall (lin3xv7_read.markFit P) (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) /\
 lin3xv7_read.markFit P (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0 /\
 (0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P))%Z /\ (shortCost (P+(P-n)) n T mod 4=0)%Z /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P j x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 pose proof low_fallen as F. destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_facts _ _ _ _ _ _ _ _ _ F).
Qed.
Definition roomFor (g:N) (r:nat) : Prop := let '(_,(_,n,T,_)):=cascade P j x in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) r.
Theorem room_two g : (446*(scale P*scale P)<=Z.of_N g)%Z -> (Z.of_N g<=64*p4 (Pnx P))%Z -> rN g=3 -> roomFor g 3.
Proof.
 intros Fl Fu Fr. unfold roomFor. pose proof low_fallen as F. destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_two _ _ _ _ _ _ _ _ _ F g Fl Fu Fr).
Qed.
Theorem room_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> (150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P)%Z -> roomFor (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec Xl. unfold roomFor. pose proof low_fallen as F. destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_zero _ _ _ _ _ _ _ _ _ F b c RA Eb Ec Xl).
Qed.
(* the slot: its fee and the older word behind it *)
Definition lowRead (g:N) (b:option N) : Prop := (Z.of_N g<=64*p4 (Pnx P))%Z /\ match b with
 | None => roomFor g 3
 | Some gf => roomFor g 1 /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3 end.
Theorem read_slot x0 mg g b : x0<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lowRead g b -> lin3xv7_root.readP x0 mg P (fun R=>cascadeBack P j x g (runsB P b R)) (lin3xv7_root.endF b) (lin3xv7_root.endG x0 P b).
Proof.
 intros X01 R0 R1 Rd. pose proof low_fallen as F. unfold cascadeBack. unfold lowRead,roomFor in Rd.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_slot _ _ _ _ _ _ _ _ _ F x0 mg g b X01 R0 R1 Rd).
Qed.
End Low.
End lin3xx7_read.

Module lin3e774_entry.
Import lin3e41_tow lin3e230_enter lin3e276_trail lin3e35_cst lin3e230_cost lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc
 lin3e20_zone lin3e276_enter lin3e525_tick lin3e530_ledger lin3e570_row lin3e594_prefix lin3e664_prefix lin3e665_align lin3e695_turn lin3e767_cross
 lin3e769_ready lin3e774_inside.
Local Open Scope Z_scope.
Local Opaque rowPrice passGaps.
Theorem train_entry d r u z g gf s n Y :
 let P:=dP d in let x:=rowPrice d r u in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 trainPrice d x -> (4100<=g)%N -> slotReady P x g -> 0<=thirdGap P gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u ->
 exists Bs j m, left_labels P (rowList d r u) (rowIn d r u) s n Bs /\ ge2 Bs /\
 measured_child P x g j m /\
 forall l Rt, upAt P l s n Y (denZ P [(passGaps d r u (u/2)++[sixGap P],Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) j m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros P x V Long Dig Pres Band Hg W U S0 R.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz.
 destruct (to_slot d r u z s n Y V Long (proj1 (train_limits _ _ Sz Band)) Pres S0 R)
   as (Bs & a0 & b0 & Path & EBl & Due).
 destruct (train_merge d x _ _ _ _ _ a0 b0 D Sz Band (Dig u _ (le_n _) (le_n _)) Path Due)
   as (a & b & Rem & rho & m & X & M & O & Q).
 assert (Z0:left_labels P (rowList d r u) (rowIn d r u) s n Bs).
 { unfold left_labels,rowList. unfold rowIn.
   assert (Le:(u/2<=u)%nat) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
   rewrite (drop_ledger _ _ _ (proj1 (proj2 D)) u (u/2)%nat P Le).
   unfold ledger,tagged. replace (S u-1)%nat with u by lia.
   rewrite map_map. exact EBl. }
 fold P in M,O,Q. replace (PEof P) with (2*S P+2)%nat in Q by (unfold PEof;lia).
 exact (lin3e526_child.child_from P x g gf _ (left_labels P (rowList d r u) (rowIn d r u)) s n Y Bs a b _ rho m (proj1 D) W Hg U X M Z0 O Q).
Qed.
End lin3e774_entry.

Module lin3e774_pass.
Import lin3e41_tow lin3e230_cost lin3e20_zone lin3e525_tick lin3e672_lean lin3e570_row lin3e530_ledger lin3e594_prefix lin3e664_prefix lin3e665_align
 lin3e695_turn lin3e768_pass lin3e769_ready lin3e774_inside lin3e774_entry.
Local Opaque thirdGap.
Theorem train_parent d r u z g gf R v T :
 let P:=dP d in let x:=rowPrice d r u in let h:=u/2 in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 trainPrice d x -> (4100<=g)%N -> slotReady P x g -> (0<=thirdGap P gf)%Z ->
 walks (Pnx P) (further P x g gf) [] R v T ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,Some gf)] R
   ((passGaps d r (S u) h++[backGap P x g],None,None)::v) T.
Proof.
 intros P x h V Long Dig Pres Band Hg Check U Child.
 pose proof (lin3e673_carry.parent_from P (rowIn d r u) (passGaps d r u h++[sixGap P]) (rowList d r u) g gf x [] R v T U
   (fun s n Y S0 E=>train_entry d r u z g gf s n Y V Long Dig Pres Band Hg Check U S0 E) Child) as W.
 unfold rowList,rowIn in W.
 rewrite drop_ledger in W by (pose proof (proj1 (proj2 (proj1 V)));pose proof (Nat.Div0.mul_div_le u 2);lia).
 exact W.
Qed.
End lin3e774_pass.

Module lin3e774_resume.
Import lin3e41_tow lin3e323_base lin3e525_tick lin3e570_row lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e666_tail lin3e672_lean lin3e674_clock
 lin3e716_rear lin3r_rules lin3e20_zone lin3e227_upper lin3e230_cost lin3e551_read lin3e695_edge lin3e729_row lin3e716_iter lin3e732_parent
 lin3e558_quiet lin3e766_growth lin3e768_pass lin3e769_ready lin3e774_inside lin3e771_resume lin3e774_pass.
Local Opaque tollL passGaps rowIn rowPrice backGap further.
Theorem train_pair A d r i u m z R c j g gf U :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> readyRow d r i u m -> (dM d<x<tollL P)%Z ->
 trainPrice d x -> slotReady P x g -> (0<=thirdGap P gf)%Z ->
 tl z=[] -> walks (Pnx P) (further P x g gf) [] R [] U ->
 A R u z c -> present d r u z -> visible z=(j,sixGap P,Some g,Some gf) ->
 exists dst,c -[tm]->* dst /\ A (afterExtra d r u m g U) m [] dst.
Proof.
 intros P T x Flex Walk Lt Ready Price Band Check Room Empty Child Start Pres View.
 destruct (Ready Lt) as (V & L & Rap & Long & Line & Dig).
 pose proof (proj2 Pres) as Stock. unfold stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj2 Stock).
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View in Old. fold P T in Old.
 assert (EqT:T=R) by (unfold T;now rewrite Empty).
 rewrite <-EqT in Child.
 pose proof (train_parent d r u z g gf T [] U V Long Dig Pres Band W Check Room Child) as Act.
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[sixGap P],Some g,Some gf)] T).
 { unfold P at 1. rewrite (proj2 Old). cbn [runsZ]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ Lt (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig (proj1 Price)) as Later.
 set (w:=backGap P x g).
 assert (Keep:kept d r (S u) (u/2) U
   ((passGaps d r (S u) (u/2)++[w],None,None)::[]) (runsZ P (([w],None,None)::[]) U)).
 { split.
   - destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
     destruct (lt_dec (wideMarker d r u) (u/2)) as [J|J].
     + pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as B.
       change (tollL P<=x)%Z in B. lia.
     + replace (u/2) with (wideMarker d r u) by lia. exact Good.
   - cbn [runsZ]. rewrite split_trail. reflexivity. }
 destruct (run_kept A d r (S u) (u/2) U _ mid _ m (m-S u)
    Flex Walk V Rap Line Later Next Keep ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
End lin3e774_resume.

Module lin3x48_gstop.
Import lin3b2_rle.
Definition tdT := list run -> nat -> nat -> nat -> N -> list run -> Prop.
End lin3x48_gstop.

Module lin3w37_chain.
(* After the root, a possible extra visit is part of the first row.
   Its lower bound will restore the missing part of the height. *)
Import Individual62 lin3b2_rle lin3e20_zone lin3e37_lean lin3e41_tow lin3e108_l1s lin3e112_join lin3e221_loop lin3e223_place lin3e584_row lin3e705_end
 lin3e706_single lin3e706_join lin3f27_link lin3v19_hbot.
Definition childHeadX n z (TD:lin3x48_gstop.tdT) hh (b:bool) fr : Prop :=
 let k:=level n in let P:=Pnx (upperP k) in let D:=dP (profile k (S z)) in
 forall U h a t g R Fb, TD U h a t g R -> (L6K k<=g)%N ->
 exists e y obj len,lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\
   frontAt 21 P fr y e /\ baseH n hh<=y+(if b then P+2 else 0) /\ y<=4*D /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
End lin3w37_chain.

Module lin3v16_mfour.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e705_end lin3e705_gate.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Opaque lastTurn.
Definition uWide n : nat := turnsLeft (S n) (tailPairs (lastTurn (level n))).
End lin3v16_mfour.

Module lin3x47_root.
Import Individual62 lin3e714_train lin3e717_paid lin3e41_tow lin3e227_upper lin3e573_order lin3e257_measured lin3e259_index lin3e504_hist lin3e695_law
 lin3e696_last lin3e671_law.
Local Opaque valueAt rootDate.
Definition fullPay k : N :=
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 Z.to_N (valueAt d r C (markerAt 2 C)-tollL (dP d)).
Theorem full_ends k y :
 let d:=lowD k 3 in
 6<=k -> ~rootFirst k (rootDate k) -> rootFull k (rootDate k) -> y<=lin3e714_train.limit (dP d) ->
 lin3e717_paid.endBounds (dP d) y (fullPay k).
Proof.
 intros d K NF Fu Y. exact (lin3f20_seed.full_end k y K NF Fu Y).
Qed.
End lin3x47_root.

Module lin3x93_route.
Import Individual62 lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured lin3e504_update lin3e505_pay lin3e504_hist lin3e259_index lin3e549_bounds
 lin3e557_band lin3e557_fields lin3e507_seq lin3e229_hit lin3e255_tick lin3e516_origin lin3e507_bill lin3e271_full lin3e546_order lin3e42_fast lin3e38_fin
 lin3e288_class.
Theorem hit_bandE P b c x : RegSz P ->
 (0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P -> b<=x ->
 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 4*Z.of_nat (2*S P+2)+8<=hitY P b c x /\ 15*hitY P b c x+16<=44*4^Z.of_nat (2*S P+2))%Z.
Proof.
 intros Reg B0 B1 C0 C1 O X. pose proof (A_big _ Reg). pose proof (n_A _ Reg).
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^4)%Z with 256%Z. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (2*Z.of_nat P+4)%Z by lia.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (0<=A*(x-b))%Z by (apply Z.mul_nonneg_nonneg;lia).
 assert (0<=A*b)%Z by (apply Z.mul_nonneg_nonneg;lia).
 replace (A*(32+128*(x-b)))%Z with (32*A+128*(A*(x-b)))%Z by ring.
 assert (A*(x-b)=A*x-A*b)%Z by ring.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) X) as X1.
 replace (A*(15*(12*Z.of_nat P+16+4*x)))%Z with (180*(A*Z.of_nat P)+240*A+60*(A*x))%Z in X1 by ring.
 replace (A*(352*A))%Z with (352*(A*A))%Z in X1 by ring.
 assert (0<=A*Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;lia).
 split;lia.
Qed.
(* At the first payment above the ceiling both lines use the same bound. *)
Local Transparent lin3h16_e507_seq.fee lowD.
Section Line.
Context {LINE_ : lin3h15_base.Line}.
Theorem over_edge k u :
 let P:=upperP k in let d:=rootAge u in let x:=lin3h15_e505_pay.exitPay k (callDate u) (S (S d)) in
 6<=k -> lin3h68_root.firstOverL LINE_ k (callDate u) ->
 (15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P)%Z ->
 lin3e582_route.childReady (2*S P+2) (lin3e229_hit.hitValue P x (Z.of_N (lin3h16_e507_seq.fee k d))).
Proof.
 intros P d x K F X. set (h:=lin3x15_pay.payWidth k d). set (y:=lin3h15_e505_pay.exitPay k).
 assert (EC:callDate u=2*d+3) by (unfold callDate,d,rootAge;lia).
 pose proof (proj1 F (2*d+2) ltac:(lia)) as L. unfold lin3h68_root.limitL in L.
 assert (B:forall q m,(q<=2*d+2)%nat -> m=markerAt 2 q -> (0<=y q m<=M2K k)%Z).
 { intros q m Q M. exact (lin3h17_e557_band.actual_range k q m (2*d+2) ltac:(lia) Q L M). }
 pose proof (B (2*d+1) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as B1.
 pose proof (B (2*d+2) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as C1.
 assert (O:(y (2*d+1)%nat (S d)<=x)%Z).
 { unfold x,y. rewrite EC,<-!lin3h15_e505_pay.mark_out by lia. unfold lin3h15_e504_update.mark. rewrite !lin3h15_e504_hist.written_value by lia.
   eapply Z.le_trans;[apply lin3h17_e546_order.later_index;[lia|lia]|].
   eapply Z.le_trans;[apply lin3h17_e546_order.later_index;[lia|lia]|].
   replace (S (S (S (2*d+1)))) with (S (2*d+3)) by lia. apply lin3h17_e546_order.older_index;lia. }
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as M. change (4*M2K k<=4^Z.of_nat P)%Z in M.
 pose proof (proj1 (regA_PL k 1 ltac:(lia))) as Reg. change (RegSz P) in Reg.
 assert (E:hitValue P x (Z.of_N (lin3h16_e507_seq.fee k d))=hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
 { change (hitValue (dP (lowD k 3)) x (Z.of_N (train_cost (dP (lowD k 3)) (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d))))=
     hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
   rewrite (train_price (lowD k 3) _ _ (root_ok k (k+5) (k+6) 3 ltac:(lia)) (proj1 B1) (proj1 C1)).
   exact (hit_closed P _ _ x Reg). }
 pose proof (hit_bandE P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x Reg (proj1 B1) ltac:(lia) (proj1 C1) ltac:(lia) O X) as Band.
 destruct (@lin3x15_pay.all_payment LINE_ k d ltac:(lia)) as (Lw & H). fold h in Lw,H.
 assert (Eh:hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x=lin3h16_e507_bill.realHit k d x).
 { unfold lin3h16_e507_bill.realHit. replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
   unfold y. rewrite !lin3h17_e516_origin.rise_mark by (clear - K;lia). reflexivity. }
 rewrite E.
 rewrite Eh in Band |- *.
 change P with (dP (root k h h 3)).
 apply (lin3x71_child.root_edge _ (dkc (root k h h 3)) (djc (root k h h 3)) (dkk (root k h h 3)));[lia|exact (proj2 Band)|].
 exact (eq_trans (lin3h16_e507_bill.charge_window k d h h 3 x ltac:(lia) Lw ltac:(lia)) H).
Qed.
End Line.
End lin3x93_route.

Module lin3xs4_roots.
(* The stop sees the same first, full or empty root over any bottom.
   Its return reading, including occupied roots, is in lin3ya6_proot. *)
Import lin3e259_index lin3e670_initial lin3e695_law lin3e221_loop lin3r_rules lin3e671_law lin3e223_place lin3e35_kap lin3e787_site.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation mkG := lin3xt2_prod.mkG.
Local Notation rootG := lin3xt2_prod.rootG.
Local Notation RootLawB := lin3xt2_prod.RootLawB.
Local Notation slots := lin3e720_land.slots.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Opaque rootDate upperP.
Local Transparent lin3e787_visit.lastRearB lin3e787_seed.seedB lin3v15_empty.emptySlot.
Lemma bottomB_slots k B : lin3e787_seed.bottomB k B=slotRuns (upperP k) (slots k (rootDate k)) B.
Proof. unfold lin3e787_seed.bottomB,lin3e716_fields.originalRear,lin3e729_slots.slotRuns. cbv zeta. destruct (slots k (rootDate k)) as [[[a G] x] b]. reflexivity. Qed.
Section Roots.
Variable n0 : nat.
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Definition firstR (f:lin3f27_link.front) : rootG := mkG C (mk2 C) (slotRuns P (slots k C)) f.
Definition extraR (f:lin3f27_link.front) : rootG := mkG (S C) (mk2 C) (lin3x47_face.paidBase P (lin3x47_root.fullPay k) (slots k C)) f.
Definition voidR (f:lin3f27_link.front) : rootG := mkG (S C) (S (mk2 C)) (slotRuns P (lin3v15_empty.emptySlot k)) f.
Definition occR (f:lin3f27_link.front) : rootG := mkG (S C) (mk2 C) (slotRuns P (slots k (S C))) f.
Hypothesis K : 6<=k.
Theorem first_law f : lin3e695_law.rootFirst k C -> RootLawB n0 (firstR f).
Proof.
 intros F B c At. destruct (lin3e787_site.root_siteB n B c K (or_introl F) At) as (dst & Run & S0). exists dst. split;[exact Run|].
 pose proof (lin3xs4_stop.site_zero n B dst S0) as S1. rewrite (lin3xi2_step.first_rearB k B F) in S1. exact S1.
Qed.
Theorem extra_law f : ~lin3e695_law.rootFirst k C -> lin3e696_last.rootFull k C -> RootLawB n0 (extraR f).
Proof.
 intros NF Fu B c At. destruct (lin3e787_site.root_siteB n B c K (or_intror (or_introl Fu)) At) as (dst & Run & S0). exists dst. split;[exact Run|].
 pose proof (lin3xs4_stop.site_zero n B dst S0) as S1. unfold lin3e787_visit.lastRearB,lin3e787_seed.seedB in S1. cbv zeta in S1.
 destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [_|X];[|contradiction].
 rewrite bottomB_slots in S1. exact S1.
Qed.
Theorem void_law f : lin3e670_initial.rootEmpty k C -> RootLawB n0 (voidR f).
Proof.
 intros E B c At. destruct (lin3v15_empty.empty_not_first k C (lin3r_rules.le_4_6 _ K) E) as [NF NU].
 destruct (lin3e787_site.root_siteB n B c K (or_intror (or_intror E)) At) as (dst & Run & S0). exists dst. split;[exact Run|].
 pose proof (lin3xs4_stop.site_zero n B dst S0) as S1. unfold lin3e787_visit.lastRearB,lin3e787_seed.seedB in S1. cbv zeta in S1.
 destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [X|_];[contradiction|].
 unfold voidR,lin3xt2_prod.rearG,lin3v15_empty.emptySlot. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB]. destruct (slots k C) as [[[a G] x] b]. exact S1.
Qed.
End Roots.
End lin3xs4_roots.

Module lin3xv2_cover.
(* first_dec : the root is first or not. *)
(* The root is first at the date C or it is not. *)
Import lin3e695_law lin3e221_loop lin3r_rules lin3e671_law lin3e35_kap.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e227_upper.tollL rootDate.
Lemma first_dec k C : lin3e695_law.rootFirst k C \/ ~lin3e695_law.rootFirst k C.
Proof.
 unfold lin3e695_law.rootFirst. cbv zeta. set (a:=lin3e227_upper.tollL _). set (b:=lin3e570_row.rowPrice _ _ _). set (c:=lin3e9_unit.AP _).
 destruct (Z_le_gt_dec a b);[left;left;assumption|]. destruct (Nat.eq_dec (C mod 2) 1) as [E|E];[|right;intros [H|[H _]];[lia|contradiction]].
 destruct (Z_lt_le_dec c b);[left;right;split;assumption|right;intros [H|[_ H]];lia].
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis (Kz:k=z+7).
(* The root date is odd: 1 or 3 mod 4. *)

Lemma odd_mod4 : C mod 2=1 -> C mod 4=1 \/ C mod 4=3.
Proof. intro O. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia. Qed.

End Cover.
End lin3xv2_cover.

Module lin3ya6_mid.
(* The occupied root at C = 1 mod 4 in the middle band (112 X < 15 A, A < 8 X + 3 P + 12), over any rows. The visit is the ordinary merge visit; the
   exact count comes from the digits of the contact value (lin3e20_zone.merges).
   mid_merge : the merge as a walk over any rest z, for every level. *)
Import lin3e41_tow lin3e276_trail lin3e35_cst lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e27_merge lin3e34_tr lin3e525_tick
 lin3e40_cross lin3e38_sz lin3v12_mid lin3e672_lean lin3m2_ahalf lin3d27_death lin3e17_val lin3k_phi.
Local Open Scope Z_scope.
Theorem mid_merge d r vs g z R :
 let P:=dP d in let x:=lastPaid P r vs in
 let A:=128*4^Z.of_nat P in let PE:=(2*S P+2)%nat in
 let OG:=OGc (S P) (KR P) true in let PEv:=PEc (S P) (KR P) true in
 midScan d r vs -> (4100<=g)%N -> 0<=(A+1)*x+OG ->
 A*x+PEv-psi (FE PE tE) 0+Z.of_nat (cOv PE)<=Z.of_N g-4 ->
 walks P r (lvOf P (vs,sixGap P,Some g,None)::z) R
  (lvOf P (removelast (newL P r vs),Z.to_N ((A+1)*x+OG),None,
     Some (Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))))::z) R.
Proof.
 intros P x A PE OG PEv Scan Hg Hown Hroom X G s n Hs EX EG l0.
 pose proof (proj1 (proj1 Scan)) as HP. fold P in HP.
 assert (Er:Z.of_N G-Z.of_N (bOf (S P) s)=r) by (clear - EG;lia).
 destruct (mid_labels d r vs s n G Scan Hs Er) as (Bs & a & b & h & rho & m & Path & Merge & Lbl & O & V).
 unfold left_labels in Lbl. rewrite EX in Lbl.
 exact (row_merge P (KR P) s n G X x _ _ g z _ _ _ _ _ _ ltac:(clear - HP;lia)
   Path Merge Hg Hroom O V Lbl R l0).
Qed.
End lin3ya6_mid.

Module lin3ya6_one.
(* The occupied root at C = 1 mod 4 over any rows: the bottom B under the root is a variable, so row two may also be unpaid at 0 mod 4 (one bare gap).
   one_left : the visit; occ_law : up to the stop site. The price is lin3x05_three.mergePrice (lin3x05_merge.edge_root: 15 A <= 352 X is enough). *)
Import lin3e221_loop lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e42_fast lin3e504_hist lin3e257_measured lin3e671_law
 lin3e594_prefix lin3e669_origin lin3e669_align lin3e558_quiet lin3e525_tick lin3e34_tr lin3e525_plan lin3e259_index lin3e573_order lin3v09_root
 lin3e288_reserve lin3v12_slot lin3e716_fields lin3e735_fee lin3e505_pay lin3e786_fields.
Local Opaque lin3h15_e504_hist.due lin3e720_land.slots.
Definition occBot k (B:list lin3b2_rle.run) : list lin3b2_rle.run := let '(_,G,a,b):=lin3e720_land.slots k (S (lin3e671_law.rootDate k)) in lin3e716_fields.originalRear k G a b B.
Theorem one_left n B c :
 let k:=level n in let C:=rootDate k in
 6<=k -> C mod 4=1 -> lin3x05_three.mergePrice k C -> lin3e787_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xt2_site.leftAt n (occBot k B) dst.
Proof.
 intros k C K Ph Price (Arr & Rear & _). pose proof (root_date k (lin3r_rules.le_4_6 _ K)) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=lowD k 3). set (r:=lin3e504_hist.due k 0). set (m:=markerAt 2 C). set (P:=dP d).
 destruct (landed_fields n C c _ (lin3r_rules.le_4_6 _ K) F Arr) as (G & a & b & Vis & _ & Stock & I & At).
 fold k in Vis. fold k d r m in I,At.
 destruct (lin3x05_slot.slots_step k C (lin3r_rules.le_4_6 _ K) F L12 Ph) as (G0 & a0 & Rich & Pos & S1 & S2).
 rewrite S1 in Vis. injection Vis as EG Ea Eb. subst G a b.
 change (upperP k) with P in Rich,S2,At. fold m in S2.
 destruct (lin3x05_three.root_mid k C (lin3r_rules.le_4_6 _ K) F Price) as (Scan & LP & RL & New). fold d r m P in Scan,LP,RL,New.
 pose proof (proj1 (bottom_ready k (lin3r_rules.le_4_6 _ K))) as V. fold d r in V.
 pose proof (floor_value d r C m V ltac:(unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia)) as X0.
 pose proof (proj1 (proj2 V)) as Reg. pose proof (proj1 V) as (_ & _ & _ & LO & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _ & _).
 fold P in Reg,HOG,HKU.
 pose proof (proj2 (proj2 Price)) as XA. fold d r m P in XA.
 pose proof (large_any P (valueAt d r C m) G0 a0 (regA_PL k 1 ltac:(lia)) Rich Pos XA) as Room.
 unfold MRof in Room.
 assert (XE:exitPay k C m=valueAt d r C m).
 { unfold lin3h15_e505_pay.exitPay. rewrite <-(bottom_cash k C ltac:(lia)). reflexivity. }
 rewrite XE in S2.
 assert (Hg:(4100<=hold P G0 a0)%N).
 { apply lin3e558_quiet.read_stock in Stock. destruct Stock as (_ & Hg & _). exact Hg. }
 assert (Act:lin3e672_lean.walks P (rowIn d r C) [lvOf P (saved d r C m,sixGap P,Some (hold P G0 a0),None)] B
   [lvOf P (saved d r (S C) m,middleFee P (valueAt d r C m),None,Some (save P G0 a0 (valueAt d r C m)))] B).
 { rewrite <-RL. unfold middleFee,save. cbv zeta. rewrite <-LP.
   refine (lin3ya6_mid.mid_merge d (rowIn d r C) (saved d r C m) (hold P G0 a0) [] B Scan Hg _ _);fold P;rewrite LP.
   - assert (0<=128*4^Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
     assert (0<=valueAt d r C m)%Z by lia. nia.
   - exact Room. }
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 destruct (lin3e673_free.free_walk n (Fb1R (S n)) B C _ c _ _ (root_room n C K F) At Act) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xt2_site.leftAt. fold k C d r m.
 exists B. eexists. split;[exact End|].
 unfold occBot. fold C. rewrite S2.
 exact (root_kept d r (S C) m _ _ _ B New).
Qed.
Theorem occ_law n B c : let k:=level n in 6<=k -> lin3e671_law.rootDate k mod 4=1 -> lin3x05_three.mergePrice k (lin3e671_law.rootDate k) -> lin3e787_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3xt2_site.leanRearR k (occBot k B)) dst.
Proof.
 intros k K M P At. destruct (one_left n B c K M P At) as (mid & R1 & L). destruct (lin3xt2_site.left_site n _ mid K L) as (dst & R2 & S2).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
End lin3ya6_one.

Module lin3ya6_three.
(* The occupied root at C = 3 mod 4 over any rows that take one more visit.
   The root's turn walks through row two once more, at the date S finalCall C. Here that walk is a hypothesis about the rows alone: again k B B1 (row two
   over the rest, B, becomes B1). three_edge_left, three_edge_law : the root's turn, and up to the stop site. *)
Import lin3e221_loop lin3e549_bounds lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e437_six lin3e554_source lin3e504_hist
 lin3e257_measured lin3e323_base lin3e671_law lin3e594_prefix lin3e669_origin lin3e673_free lin3e558_quiet lin3e525_tick lin3e34_tr lin3e672_lean lin3e668_law
 lin3e38_sz lin3e20_zone lin3e259_index lin3e573_order lin3v09_root lin3e716_fields lin3e720_law lin3e505_pay lin3e786_fields lin3x05_one lin3e549_second
 lin3x05_three.
Local Opaque initialUpper lin3h15_e504_hist.due.
Definition again k (B B1:list lin3b2_rle.run) : Prop := let d:=secondD k in
 exists w T,walks (dP d) (rowIn d (initialUpper k) (S (finalCall (rootDate k)))) [] B w T /\ runsZ (dP d) w T=B1.
(* contact up to the edge 15 A <= 352 X, A = 12P+16+4x *)
Theorem three_edge_left n B B1 c :
 let k:=level n in let C:=rootDate k in let x:=valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) in
 6<=k -> C mod 4=3 -> mergePrice k C -> (15*(12*Z.of_nat (upperP k)+16+4*x)<=352*4^Z.of_nat (upperP k))%Z -> again k B B1 -> lin3e787_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xt2_site.leftAt n (lin3ya6_one.occBot k B1) dst.
Proof.
 intros k C x K Ph Price X4 Toll (Arr & Rear & _). pose proof (root_date k (lin3r_rules.le_4_6 _ K)) as F. fold C in F,Arr,Rear.
 pose proof (root_large k K) as L12. fold C in L12.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c _ (lin3r_rules.le_4_6 _ K) F Arr) as (G & a & b & Vis & _ & Stock & I & At).
 fold k in Vis. fold k d r m in I,At.
 pose proof (lin3i24_root.third_slots k C ltac:(lia) L12 Ph) as S1. cbv zeta in S1.
 set (u:=S (finalCall C)) in *. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G a b.
 pose proof (lin3x05_carry.call_date C L12 Ph) as CD. fold u in CD.
 assert (EM2:S (S (lin3e557_fields.rootAge u))=m) by exact EM.
 destruct (root_mid k C (lin3r_rules.le_4_6 _ K) F Price) as (Scan & LP & RL & New). fold d r m P in Scan,LP,RL,New. fold x in LP.
 assert (XE:exitPay k (callDate u) (S (S (lin3e557_fields.rootAge u)))=x).
 { rewrite <-CD,EM2. unfold x,lin3h15_e505_pay.exitPay. rewrite <-(bottom_cash k C ltac:(lia)). reflexivity. }
 pose proof F as Fu. rewrite CD in Fu.
 pose proof (@lin3x93_route.over_edge false k u K Fu) as Rt. cbv zeta in Rt. rewrite XE in Rt. specialize (Rt X4).
 pose proof (lin3x05_carry.over_third k u (lin3r_rules.le_4_6 _ K) Fu) as TG.
 pose proof (lin3x05_carry.over_amount k u K Fu) as Amt. cbv zeta in Amt. rewrite XE in Amt.
 pose proof (lin3x05_carry.over_token k u (lin3r_rules.le_4_6 _ K)) as Tok. cbv zeta in Tok. rewrite XE in Tok.
 change (upperP k) with P in Rt,TG,Amt,Tok,At.
 fold d r m in Stock. change (upperP k) with P in Stock.
 apply lin3e558_quiet.read_stock in Stock.
 assert (Row:lin3xb1_mid.midRowC d (rowIn d r C) (saved d r C m) (sixGap P) (lin3e720_law.placed k u) (merged k u)).
 { split;[exact Scan|]. split;[exact Stock|].
   pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Scan)))))) as Ou. cbv zeta in Ou.
   fold P in Ou. rewrite LP in Ou. rewrite <-Ou. exact (conj Rt TG). }
 destruct Toll as (w & Tail & Act2 & Eq2). fold C u in Act2.
 change (walks (Pnx P) (rowIn (secondD k) (initialUpper k) u) [] B w Tail) in Act2.
 rewrite <-Amt in Act2.
 pose proof (lin3xb1_mid.mid_walkC d (rowIn d r C) (saved d r C m) (sixGap P) (lin3e720_law.placed k u) (merged k u) [] B w Tail Row
   ltac:(fold P;rewrite LP;exact Act2)) as Up.
 fold P in Up. unfold afterCarry in Up. rewrite RL,LP in Up. change (lin3e720_law.placed k u) with (lin3e507_seq.fee k (lin3e557_fields.rootAge u)) in Up at 2.
 rewrite Tok in Up. unfold d,r in Up. rewrite (root_cash k C ltac:(lia)) in Up. fold d r in Up.
 pose proof (root_room' n C K F) as Rm.
 destruct (free_walk n (Fb1R (S n)) B C _ c Tail _ Rm At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xt2_site.leftAt. fold k C d r m.
 exists Tail. eexists. split;[exact End|]. split;[exact New|].
 unfold lin3ya6_one.occBot. fold C. rewrite (lin3x05_carry.slots_next k C L12 Ph). fold u. unfold originalRear. cbn [lvOf runsZ runsA runsB].
 rewrite split_trail. f_equal. change (upperP k) with P. change (dP (secondD k)) with (Pnx P) in Eq2. fold P. rewrite Eq2.
 replace (Z.to_N (normalGap k (S u)+2)-2)%N with (Z.to_N (normalGap k (S u))) by lia. reflexivity.
Qed.
Theorem three_edge_law n B B1 c : let k:=level n in let C:=rootDate k in let x:=valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) in
 6<=k -> C mod 4=3 -> mergePrice k C -> (15*(12*Z.of_nat (upperP k)+16+4*x)<=352*4^Z.of_nat (upperP k))%Z ->
 again k B B1 -> lin3e787_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B1)) dst.
Proof.
 intros k C x K M P X Ag At. destruct (three_edge_left n B B1 c K M P X Ag At) as (mid & R1 & L). destruct (lin3xt2_site.left_site n _ mid K L) as (dst & R2 & S2).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
End lin3ya6_three.

Module lin3ya6_parts.
(* Root and rows of a pinch or fold level as independent arguments. The meeting point is lin3e787_seed.atRootB n B c: the machine has arrived at the root
   with any bottom B.
   lin3xt2_prod.RootLawB R says that for every bottom B, from atRootB n B c the machine reaches the stop site with the rear rearG R B.
   one_B proves this for an occupied root at C = 1 mod 4 under the edge bound.
   RootLawAgain R : the same for the occupied root at C = 3 mod 4, which walks through row two once more (lin3ya6_three.again). *)
Import Individual62 lin3r_rules lin3e221_loop.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation rearG := lin3xt2_prod.rearG.
Section Parts.
Variable (n0:nat).
(* The old arrival is a bare one with the bottom of an ordinary row two. *)
Local Notation n := (S n0).
Local Notation k := (level n).
Lemma occ_rear f B : rearG n0 (lin3xs4_roots.occR n0 f) B=lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B).
Proof.
 unfold rearG,lin3xs4_roots.occR,lin3xt2_site.leanRearR,lin3ya6_one.occBot. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB].
 destruct (lin3e720_land.slots k (S (rootDate k))) as [[[m G] a] b]. reflexivity.
Qed.
Local Notation edge := (15*(12*Z.of_nat (lin3e223_place.upperP k)+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat (lin3e223_place.upperP k))%Z.
Theorem one_B : 6<=k -> rootDate k mod 4=1 -> edge -> lin3xt2_prod.RootLawB n0 (lin3xs4_roots.occR n0 lin3f27_link.F1).
Proof. intros K M H B c At. rewrite occ_rear. exact (lin3ya6_one.occ_law n B c K M (lin3x05_merge.edge_root k (lin3r_rules.le_4_6 _ K) (lin3x05_merge.odd_one _ M) H) At). Qed.
(* The occupied root at C = 3 mod 4: its turn walks once more through row two (lin3ya6_three.again).  The rows part then says where that walk ends. *)
Definition RootLawAgain (R:lin3xt2_prod.rootG) : Prop :=
 forall B B1 c,lin3ya6_three.again k B B1 -> lin3e787_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ siteR n (rearG n0 R B1) dst.
Theorem occ_edge_B : 6<=k -> rootDate k mod 4=3 -> edge -> RootLawAgain (lin3xs4_roots.occR n0 lin3f27_link.FE).
Proof. intros K M X B B1 c Ag At. rewrite occ_rear. exact (lin3ya6_three.three_edge_law n B B1 c K M (lin3x05_merge.edge_root k (lin3r_rules.le_4_6 _ K) (lin3x05_merge.odd_three _ M) X) X Ag At). Qed.

End Parts.
End lin3ya6_parts.

Module lin3xx7_ready.
(* At the last date, three funded visits and a nonnegative fourth
   price suffice. The saved gap fits and the child gets its own input. *)
Import lin3e41_tow lin3e42_fast lin3e230_cost lin3e525_tick lin3e565_seed lin3e566_stream lin3e566_weight lin3e570_row lin3e570_block lin3e570_slots
 lin3e570_ready lin3e572_step lin3e583_block lin3e768_prior.
Local Opaque rowPrice rowGap feeAt further.
Lemma input_next d f r h :
 nextRow d f -> childClock d r h=rowIn f (nextBase d r) h.
Proof.
 intros (_ & L & C). unfold rowIn,childClock,childTerm,nextBase. rewrite L,C. reflexivity.
Qed.

Lemma last_send d r h u :
 let t:=thirdDate h in
 RegA (dP d) -> u=t+3 ->
 (forall j,j<=h -> routePaid d r j) ->
 (forall v,v<u -> rowFund d r v) -> (0<=rowPrice d r u)%Z ->
 (0<=thirdGap (dP d) (savedAt d r t (rowGap d r h)))%Z /\
 further (dP d) (rowPrice d r u) (feeAt d r t) (savedAt d r t (rowGap d r h))=childClock d r h.
Proof.
 intros t R E Pay Fund X. subst u. unfold t in *.
 destruct (extend_ready d r h R (Pay h (le_n _))) as [A B].
 - intros v V. apply Fund. rewrite date_three. lia.
 - rewrite <-date_three. exact X.
 - rewrite <-date_three in B. split;[exact B|].
   change (sentAt d r (thirdDate h) (rowGap d r h)=childClock d r h).
   rewrite date_three,sent_gap by exact (proj1 (proj2 (proj1 A))).
   refine (stream_law d r h _). intros j J. destruct (Nat.eq_dec j h) as [->|N];[exact A|].
   exact (route_ready _ _ _ R (Pay j J) (Pay (S j) ltac:(lia))).
Qed.
End lin3xx7_ready.

Module lin3xx7_slot.
(* The final price can exceed the row ceiling. Its charge still bounds
   the hit in the interval where any accepted window takes the child. *)
Import lin3e41_tow lin3e42_fast lin3e229_hit lin3e271_full lin3e570_row lin3e570_slots lin3e572_short lin3e573_order lin3e573_land lin3e583_link
 lin3e769_ready lin3e772_index.
Local Opaque rowPrice rowFund capital.
Lemma price_hit d r t :
 RegA (dP d) -> rowFund d r (S t) -> rowFund d r (S (S t)) ->
 hitAt d r t=hitY (dP d) (rowPrice d r (S t)) (rowPrice d r (S (S t))) (rowPrice d r (t+3)).
Proof.
 intros R F G. unfold hitAt,feeAt.
 rewrite (train_price d _ _ (proj1 (proj1 F)) (proj1 (price_cap _ _ _ F))
   (proj1 (price_cap _ _ _ G))). exact (hit_closed _ _ _ _ (proj1 R)).
Qed.

Lemma wide_slot d r t u :
 let P:=dP d in let x:=rowPrice d r u in
 RegA P -> (0<=capital d r)%Z -> u=t+3 ->
 (forall v,v<u -> rowFund d r v) ->
 (15*chargeAt P x<=352*4^Z.of_nat P)%Z ->
 priceAccepts d r t x -> slotReady P x (feeAt d r t).
Proof.
 intros P x R C E F Ch A. unfold x in *. subst u.
 pose proof (F (S t) ltac:(lia)) as B. pose proof (F (S (S t)) ltac:(lia)) as D.
 destruct (price_cap _ _ _ B) as [B0 B1]. destruct (price_cap _ _ _ D) as [D0 D1].
 pose proof (row_order d r (S t) (t+3) (proj1 (proj1 B)) C ltac:(lia)) as O.
 destruct (lin3x93_route.hit_bandE P _ _ _ (proj1 R) B0 B1 D0 D1 O Ch) as [L H].
 change (lin3e582_route.childReady (2*S P+2) (hitAt d r t)).
 rewrite (price_hit _ _ _ R B D).
 destruct (A ltac:(unfold P in L;lia)) as (a & j & k & W).
 apply (lin3x71_child.all_edge _ a j k _);[unfold P in *;lia|unfold P in *;lia|exact W].
Qed.
End lin3xx7_slot.

Module lin3yc1_form.
(* The root row of a level when it does not pay at its own date: one form for every kind of level.

   b (a lin3h15_base.Line, implicit)  false: the root of a child, pinch or fold level;  true: the root of the line. It fixes the start mass of the root row:
              the deck lowD k 3 is the same on both sides, only the seed `due b k 0` differs. The starting mass on the line is 1/16336 of the regular one (lin3h68_root.mass_scale).
   n          the level, k = level n, P = upperP k (all rows below the root row are read at place P), X = 4^P;
   C          the root date: the first date at which the root row is over its limit. false: lin3e671_law.rootDate k;  true: lin3yb1_own.rootC k;
   m, t       C = 4m + 12 + t with t <= 3: m whole turns of four visits since the first call, and t visits more;
   x          = lin3yb1_mnum.lx k C, the price of the marker (C+1)/2 at date C;  A = 12 P + 16 + 4 x.

   rootForm h mg : the one visit from date C to date C+1. The slot at C is read off the last call (cutRow, lin3x03_quiet); from this slot the visit walks to a
              kept row with bottom Br (visitAt); and the register that comes back later, with head digit h (0: child, 1: pinch, fold and line) and margin mg,
              reads Br, leaves front f and is gr sizes longer (readP). The last clause, all older prices at C are <= AP, is what the line's tags need.

   Where the premises rootDay enter:
     7 <= k                       the sizes (RegSz), everywhere;
     firstOverL b k C             the limit holds before C: the slot and its prices (lin3yb1_mslot), and the residue of x (lin3yb1_mnum.lx_res);
                                  it fails at C: the row still has a contact, x is the price of the last marker;
     2 (8k+64) <= C               enough growth both at the last marker (lin3yc1_miss.root_adic)
                                  and two dates earlier, for the fee (lin3yb1_ladder3.fee_clear);
     C = 4m+12+t, t <= 3          which of the four slots stands at C.

   Classes with this form:   lin3yc1_miss.miss_form    AP < x < toll, C even or odd;
                             lin3yb1_ladder3.high_form  C odd, x <= AP and 352 X < 15 A.
   On the line also:         lin3xx9_root.extra_form    C odd, only the extra marker pays;
                             lin3xy3_mid.one_form       C = 1 mod 4 and 15 A <= 352 X.
   Other cases: a root that pays at C starts at C. The empty root (C even, x <= AP) has one more marker at C+1.
   At C = 3 mod 4 with 15 A <= 352 X the root walks row two once more.
   The child, pinch and fold use lin3yc1_child.form_child. The line uses
   lin3yb1_mroot.form_law with the shared bound in lin3ya7_step.rootLaw. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place.
Section Form.
Context {LINE_ : lin3h15_base.Line}.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Local Notation up n := (upperP (level n)).
(* The last visit from the slot (gap G, fee a, word b) at date C walks to a kept row with bottom B. *)
Definition visitAt (n C:nat) (G:N) (a b:option N) (B:list run->list run) : Prop := lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) -> forall R,
 exists T0 z0 w Y,runsZ (up n) z0 T0=trailRuns (lin3e594_prefix.passGaps (low n) (seed n) C (markerAt 2 C)++[G]) (runsA (up n) a (runsB (up n) b R)) /\
  lin3e672_lean.walks (up n) (@lin3h15_e504_hist.due LINE_ (level n) C) z0 T0 w Y /\ lin3e716_rear.kept (low n) (seed n) (S C) (S C/2) Y w (B R).
Definition rootForm (h:nat) (mg:Z) (n m t C:nat) : Prop := exists G a b Br f gr,
 lin3x03_quiet.cutRow n m t=(markerAt 2 C,G,a,b) /\ visitAt n C G a b Br /\ lin3xv7_root.readP h mg (up n) Br f gr /\ up n+3<=gr<=4*up n+13 /\
 (forall j,j<S C/2 -> (lin3e573_order.valueAt (low n) (seed n) C j<=lin3e9_unit.AP (up n))%Z).
Theorem form_from h mg n m t C G a b Br f gr : lin3x03_quiet.cutRow n m t=(markerAt 2 C,G,a,b) -> visitAt n C G a b Br -> lin3xv7_root.readP h mg (up n) Br f gr -> up n+3<=gr<=4*up n+13 ->
 (forall j,j<S C/2 -> (lin3e573_order.valueAt (low n) (seed n) C j<=lin3e9_unit.AP (up n))%Z) -> rootForm h mg n m t C.
Proof. intros A B D E F. exists G,a,b,Br,f,gr. exact (conj A (conj B (conj D (conj E F)))). Qed.
Definition rootDay (n m t C:nat) : Prop := 7<=level n /\ lin3h68_root.firstOverL LINE_ (level n) C /\ 2*(8*level n+64)<=C /\ C=4*m+12+t /\ t<=3.
End Form.
End lin3yc1_form.

Module lin3ya5_kstop.
(* The size of the exit behind the child can be read at any head hh.
   In the fourth merge a trail of 22+4q pairs uses the size at 21+4q. *)
Import lin3r_rules lin3e221_loop lin3b2_rle lin3e712_rest lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e699_guard lin3e706_single lin3e706_join
 lin3e112_join lin3e93_sweep lin3e20_zone lin3e705_end lin3f40_pay lin3x04_pass lin3x48_gstop.
Local Opaque p4 previousGaps lastTurn P0K.
Definition trailExitS n (TD:lin3x48_gstop.tdT) (hh cb:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear h a t g R Fb,
  TD rear h a t g R -> (L6K k<=g)%N ->
  exists e w c x obj len,
   lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ exitAt x 18 (p4 (upperP k)) w c e /\ (c=3 \/ x=XK /\ c=5) /\
   turnsLeft (S n) hh*(PK k+3)+cb+1<=w<=turnsLeft (S n) hh*(PK k+3)+cb+2+P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
    =obj (den (trailRuns (previousGaps k q) rear) 0inf).
End lin3ya5_kstop.
