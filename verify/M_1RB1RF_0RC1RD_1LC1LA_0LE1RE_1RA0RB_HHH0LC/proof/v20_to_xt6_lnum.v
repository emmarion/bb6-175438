(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e105_to_e107_skel e105_to_e707_train e110_to_h08_path e115_to_e362_gate e17_to_f74_low
 e184_to_e227_upper e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e221_to_e613_wide e222_to_e364_carry e227_to_e335_child
 e227_to_e610_mature e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e27_to_e28_merge e27_to_e38_up
 e308_factor_to_test e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e36_to_e78_old e395_to_e761_measure
 e39_to_e365_tight e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e451_to_e451_guard e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e522_to_e566_weight e610_to_h07_all e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e703_balance_to_balance
 e708_to_x04_series e713_to_e722_cap e714_to_x04_gap e732_to_v12_mid e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold
 e774_to_xf2_cut e79_to_e455_front e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor ex6u_to_xb1_scan
 ex6u_to_xt1_lscan exv_to_exv_rows f11_to_f80_f12_child f14_to_v04_gain f15_to_w59_price f17_to_h93_rows h68_to_x12_v_i40_rows h92_to_x75_band
 h94_to_x28_fser i12_to_w12_guards i24_to_x05_three i42_to_xy3_slot v16_to_xt6_lser v18_to_xf4_cut v20_to_xm9_room v21_cthree_to_cthree
 x28_to_ya7_exit.
From L3 Require lin3ex6u_base.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation rapid := lin3e318_three.rapid.
Local Notation cutsL := lin3w09_cut.cutsL.

Module lin3v20_price.
Import lin3e224_class lin3e308_gate lin3e308_test lin3e308_factor lin3b1_jump lin3e9_unit lin3e20_zone lin3e27_merge lin3e35_kap lin3e38_sz
 lin3e38_lvl lin3e39_sz lin3e42_fast lin3e223_place lin3e722_cap lin3e722_gap lin3e105_skel lin3e221_full lin3e222_child lin3e223_cycle lin3e223_token
 lin3e224_rear lin3e224_balance lin3e703_open lin3e703_balance lin3e92_inv lin3f14_gap lin3e723_word lin3e131_tgw lin3e51_wakef lin3e213_pair
 lin3e220_choice lin3e787_stop lin3f15_child lin3e93_sweep lin3f16_price.
Local Open Scope Z_scope.
Local Opaque lin3e83_law.Yq lin3e83_law.pK P0K lin3e137_cnt.cntA lin3e696_room.lastRoom lin3e699_pin.measured p4 lin3e699_guard.lastTurn.
Lemma spec_gates k i t : (7<=k)%nat -> largeExp k i t -> lin3e787_stop.stopSpec k i t lin3e787_stop.CrossFour ->
 baseGates k i t.
Proof.
 intros K A E.
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (_ & C & _).
 cbv zeta in E. destruct E as (One & Pay & Three & _).
 split;[|exact (conj Pay Three)].
 apply (merge_amount k i t ltac:(lia) (V i t ltac:(lia))).
 apply (lin3e787_stop.crossing_amount k (i+4) (S t) ltac:(lia) (V (i+4)%nat (S t) ltac:(lia))) in Three.
 apply (lin3e787_stop.crossing_amount k i t ltac:(lia) (V i t ltac:(lia))) in One.
 rewrite C in Three. lia.
Qed.
Theorem rear_priceG k bi ui j d s mm :
 (7<=k)%nat -> gates k bi ui -> carryData k bi ui s mm -> baseGates k j d ->
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof. intros K. exact (lin3f16_price.rear_price_at k bi ui j d s mm ltac:(lia)). Qed.
End lin3v20_price.

Module lin3xb7_cut.
Import Individual62 lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e570_ready lin3e525_tick
 lin3e569_track lin3e570_row lin3e664_prefix lin3e664_head lin3e665_align lin3e672_lean lin3e675_zero lin3e659_bound lin3e716_rear lin3e716_iter
 lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn lin3e9_unit lin3e9_inv.
Local Notation overV := lin3i36_visit.overV.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation routesTo := lin3w09_cut.routesTo.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation layerOK := lin3v18_second.layerOK.
Local Notation residue d := (((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z).
Lemma fits_low d r x : x mod 2=1 -> layerOK d r (S x) (x/2) -> fitsRow d r (S x) (S x/2).
Proof.
 intros Od Lay. rewrite (lin3w18_low.half_odd x Od). unfold lin3v18_second.layerOK in Lay. unfold fitsRow,pays.
 destruct Lay as [Ly|[Ly P]];[left;lia|right;split;[lia|exact P]].
Qed.
Definition crossSlot (d:ldat) (y:Z) (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(n,G,_,b):=v in (S n,lin3e525_tick.sixGap (dP d),Some (lin3e288_reserve.hold (dP d) G y),b).
Theorem cross_visit d r x z R :
 viable d r -> durable d r x -> 0<x -> x mod 2=1 -> (rowPrice d r x<=AP (dP d))%Z -> present d r x z ->
 exists w,walks (dP d) (rowIn d r x) z R w (runsZ (Pnx (dP d)) (List.tl z) R) /\
  kept d r (S x) (S x/2) (runsZ (Pnx (dP d)) (List.tl z) R) w
   (slotRuns (dP d) (crossSlot d (rowPrice d r x) (visible z)) (runsZ (Pnx (dP d)) (List.tl z) R)).
Proof.
 intros V Du X0 Od Cap Z0. set (R1:=runsZ (Pnx (dP d)) (List.tl z) R).
 pose proof (lin3i38_kept.present_kept d r x z R Z0) as Kp. fold R1 in Kp.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 Z0)) as (G & a & b & t & E & Sp).
 assert (Ea:a=None).
 { destruct a as [a|];[|reflexivity]. exfalso. change (lin3e552_start.spare (Some a)) with 0 in Sp. pose proof (Nat.div_mod x 2 ltac:(discriminate)) as D. lia. }
 subst a z. cbn [List.tl] in *. rewrite visible_row in Kp |- *.
 pose proof (proj2 Z0) as St. rewrite lin3e558_quiet.read_stock in St.
 assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (lin3e670_full.full_price d r x (x/2) V Hx Cap (fun i I=>Du x i (le_n _) I)) as [Pay Next].
 destruct (lin3e716_empty.extra_kept d r x (x/2) G b R1 (proj1 V) (proj1 Kp) Hx Pay
   ltac:(apply lin3e558_quiet.give_stock;exact St) Next) as (w & Act & Kp2).
 exists w. split.
 - refine (lin3v09_root.walk_tail (dP d) _ _ R [_] R1 w R1 _ (lin3x08_tick.goes_walk _ _ _ _ _ Act)).
   destruct Kp as [_ Eq]. cbn [slotRuns] in Eq. rewrite Eq. rewrite <-lin3e323_base.split_trail. reflexivity.
 - rewrite (lin3w18_low.half_odd x Od). exact Kp2.
Qed.
Theorem cross_rowK A d r i m h q R t c :
 let x:=thirdDate h+q in
 visitsV (dP d) (rowIn d r) m A ->
 q<=3 -> (forall v,thirdDate h<=v<x -> rowFund d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> residue d -> durable d r x -> durable d r (S x) -> x mod 2=1 -> S x<m ->
 (rowPrice d r x<=AP (dP d))%Z -> layerOK d r (S x) (x/2) -> forced d r (S x) -> markedFrom d r x ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r (S x) (S x/2) (m-S x) (slotRuns (dP d) (crossOf d r x) (runsZ (Pnx (dP d)) t R))).
Proof.
 intros x V Hq Fu Vi L Ra Li Hr Du Du1 Od Hm Cap Lay Fo Mk (z & O & Start).
 destruct O as (Pz & Ez & Et).
 destruct (lin3i38_kept.risesK d r (thirdDate h) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold x in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R x w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|].
     unfold x. rewrite Nat.add_0_r. exact Start.
   - destruct (proj1 (proj2 V) R (thirdDate h) z c (S q) false 0 w ltac:(fold x;lia) ltac:(lia) Start Act) as (c1 & Run & Next).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Next]. }
 destruct Mid as (c1 & Run1 & Start1).
 assert (X0:0<x) by (unfold x,thirdDate;lia).
 destruct (cross_visit d r x w R Vi Du X0 Od Cap Pw) as (w2 & Act2 & Kp2).
 destruct V as (F & Flat & Walk).
 destruct (Walk R x _ _ _ _ (Nat.lt_le_incl _ _ Hm) Start1 Act2) as (c2 & Run2 & Start2).
 assert (Es:crossSlot d (rowPrice d r x) (visible w)=crossOf d r x).
 { rewrite Vw. unfold crossOf,crossSlot. unfold x at 2. rewrite (lin3i49_form.ret_cut d r h q ltac:(lia)). reflexivity. }
 rewrite Es,Tw,Et in Kp2. rewrite Tw,Et in Start2.
 pose proof (lin3w18_low.aligned_next d r x (proj1 Vi) X0 Od Mk) as Al.
 pose proof (marked_later d r (S x) (proj1 Vi) Hr Al) as Mk1.
 pose proof (keep_later d r (S x) (S x/2) i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) (fits_low d r x Od Lay) Fo Mk1) as Next.
 remember (m-S x-1) as s eqn:Es1. assert (Em:m=S x+S s) by (clear - Es1 Hm;lia). clear Es1. subst m.
 destruct (lin3i38_kept.run_keptP A d r (S x) (S x/2) _ w2 c2 _ (S x+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & Kp).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|]. split;[exact End|].
 replace (S x+S s-1) with (S x+s) by (clear;lia). replace (S x+S s-S x) with (S s) by (clear;lia). exact Kp.
Qed.
Inductive cutsX : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| cx_cross P g d r l h h1 m mA i q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> residue d ->
   durable d r (thirdDate h1+q) -> durable d r (S (thirdDate h1+q)) -> (thirdDate h1+q) mod 2=1 ->
   S (thirdDate h1+q)<m -> m<=mA ->
   (rowPrice d r (thirdDate h1+q)<=AP (dP d))%Z -> layerOK d r (S (thirdDate h1+q)) ((thirdDate h1+q)/2) ->
   forced d r (S (thirdDate h1+q)) -> markedFrom d r (thirdDate h1+q) ->
   cutsX P g ((d,r)::l) h m mA ((d,r,S (thirdDate h1+q),m,crossOf d r (thirdDate h1+q))::ws).
Theorem cross_bottomL d r l P g h m mA ws A R t c :
 cutsX P g ((d,r)::l) h m mA ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V S0.
 inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Lay Fo Mk];subst.
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (lin3w09_cut.cascadeL l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (cross_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Cap Lay Fo Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 set (x:=thirdDate h1+q) in *. assert (X0:1<=x) by (unfold x,thirdDate;clear;lia).
 exists (S x),(crossOf d r x),ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) (fits_low d r x Od Lay) Fo
  (marked_later d r (S x) (proj1 Vi) Hr (lin3w18_low.aligned_next d r x (proj1 Vi) X0 Od Mk))).
Qed.
End lin3xb7_cut.

Module lin3xj2_ser.
(* the trail series of CrossFour over either origin, its head slack / full (seriesW) or a lean unit in the closing gap (seriesT). *)
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law
 lin3e92_crossz lin3e787_stop lin3f01_enter lin3e478_seed lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3h05_origin
 lin3e224_class lin3e227_relay lin3v09_head lin3v21_tight lin3v21_fser lin3e35_kap lin3e93_sweep.
Local Opaque trailIndex lin3e699_pin.measured.
Lemma room_exact ka i t : 7<=ka -> (p4 (P0K ka)<=Z.of_N (leanGap ka i t (L6K ka)))%Z -> exactRoom ka i t (L6K ka).
Proof. intros K H. pose proof (proj1 (proj2 (lin3e707_token.large_scale ka ltac:(lia)))) as Big. unfold exactRoom. unfold leanGap in H. lia. Qed.
Theorem series_leanO o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let t:=S (S d) in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossFour ->
 exactRoom ka i t g ->
 (L6K ka<=g)%N ->
 (seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) \/
  seriesT ka (leanGap ka i t g) t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\ (14<tokJ ka (i+2) (t+2))%Z) /\
 1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+4.
Proof.
 intros ka m k j d h t a u i L Room2 Test Ar Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+4 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - H K L Og ka;lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 unfold largeExp in Lg.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 pose proof Test as (_ & _ & Three & Bad).
 assert (J1:forall i c,2<=c -> (0<=lin3e134_tok.expZ i (S c))%Z ->
   (256*Yq ka i (S c)=1021*Yq ka i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 ka K)).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+t))%Z).
 { apply (cross_fail ka i t K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[(clear - U i ka m t;lia)|]. replace (S v-1) with v by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H Price) as Ct.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;(clear - A4 Ei Lg M a d i j ka m t;lia)).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { destruct Three as (_ & C). rewrite Ei. replace (t+1) with (2+S d) by (unfold t;(clear - d;lia)). exact C. }
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) t) as [Le|Lt].
 { left. exact (plan_seriesW ka _ _ v i t g K B D Ct (or_introl Le) H Exp Pay C). }
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
 - right. unfold leanGap. exact (plan_seriesT ka _ _ v i t g p K B D ltac:(lia) Tg (or_intror Ar) H Exp Pay C).
 - left. exact (plan_seriesW ka _ _ v i t g K B D Ct (or_intror Tg) H Exp Pay C).
Qed.
End lin3xj2_ser.

Module lin3xj2_tail.
(* from the shift to the trail for CrossFour, with the exact room of the closing gap in place of the head-fits test (lin3x75_room.finish_crossO_room). *)
Import lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e223_cycle lin3e222_pair
 lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e224_rear lin3e227_relay lin3e222_child lin3h94_tail
 lin3f01_enter lin3e137_cnt lin3e35_kap lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Theorem tail_leanO o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d CrossFour -> lin3v09_head.exactRoom ka (i0K ka+(a-2)) (S (S d)) (N.of_nat (6*Lp (PK ka))) ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists s m dst,c -[tm]->+ dst /\
  carryData ka (indexO o Q+8) (S (S (countO o Q))) s m /\
  let w:=lowerGap ka j d (bigToken s m) in let cr:=cycleRear ka j d w in
  (p4 (upperP ka)<=2*Z.of_nat (afterChild ka cr))%Z /\
  tailAtO o n (Lres (S n) Fb) h a (S (S d)) (N.of_nat (6*Lp (PK ka)))
    (trainRuns (PK ka) (produced ka j d) (lin3f01_enter.olderRuns ka cr Rr)) dst.
Proof.
 intros ka k j d h a L Count Room2 F Test Guard (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (En & _ & _ & Bad).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A En C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid CrossFour ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact En) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (Funded & After).
 set (cr:=cycleRear ka j d w) in *.
 rewrite <-lin3f01_enter.older_runs in After.
 assert (Facts:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\
   i0K ka+(a-2)=j+4 /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H L' Og ka; lia). }
 destruct Facts as (I1 & A4 & X & Ei & Ea).
 assert (Lg:largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 set (i:=i0K ka+(a-2)) in *.
 assert (V1:valOKh ka i (S (S d)+1)).
 { rewrite Ei. replace (S (S d)+1) with (2+S d) by (clear - d;lia). apply V. lia. }
 destruct (placed_trailO o n h (S (S d)) _ (Lres (S n) Fb) _ mid2 (pairBase ka o k+10) I1 F Ea ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S (S d))) by (rewrite Ei;unfold largeExp in Lg;unfold expOK;(clear - A4 K Lg a d j ka;lia)).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S (S d)))%Z).
 { apply (cross_fail ka i (S (S d)) K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. clear - d j;lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 destruct (lin3x75_room.finish_crossO_room o n (Lres (S n) Fb) h a (S (S d)) _ _ mid2 A4 ltac:(clear - d;lia) X ltac:(unfold h;(clear - Room2 k;lia)) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists s,x,dst. split.
 - refine (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Run).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by (clear - A4 Ge a;lia).
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move.
 - split;[exact C|]. cbv zeta. split;[exact Funded|exact End].
Qed.
End lin3xj2_tail.

Module lin3xj2_pass.
(* CrossFour as a stop of the line's last turn for every R up to 60/13. The room of the lean unit replaces the bound R <= 15/4. *)
Import Znumtheory Zpow_facts lin3e37_lean lin3e221_loop lin3e227_relay lin3h05_origin lin3r_rules lin3e35_kap lin3e27_geo lin3e36_res lin3e83_law
 lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3h92_meter.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt pK lin3e35_kap.P0K Yq Z.pow lin3h92_meter.lastTurnL.
Theorem four_spec n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat ->
 0<y -> 5*256*1021*y<2^pK k -> 2^pK k<=5*1021*256*1021*y ->
 stopSpec k (nextEight (indexO true Q+8)) (twoExtra (S (S (countO true Q)))) CrossFour.
Proof.
 intros k Q y K FD Y A B. fold k. fold Q.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as V.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & D1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 unfold stopSpec. cbv zeta.
   rewrite !crossing_amount,merge_amount by (try (clear - K;lia);apply V;clear;lia).
   rewrite C1,B1,D1,U. clear - Y A B. generalize dependent (2^pK k). intros. lia.
Qed.
Import lin3w11_tests lin3y01g_num lin3ex6u_base.
Local Open Scope bool_scope.
End lin3xj2_pass.

Module lin3xm9_ser.
(* the trail series of CrossTwo over either origin, its head slack / full (seriesW) or a lean unit in the closing gap (seriesT).  From lin3h96_series.series_gen and the case split of lin3xj2_ser.series_leanO. *)
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_cycle lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv
 lin3e92_crossz lin3f01_enter lin3e478_seed lin3f01_tight lin3f11_walk lin3f11_trail lin3f11_child lin3h94_tail lin3h94_fold lin3h05_origin
 lin3e224_class lin3e227_relay lin3v09_head lin3v21_tight lin3v21_fser lin3e35_kap lin3e93_sweep lin3e83_law.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem series_twoL o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 enables ka j d -> ~enables ka (j+2) (S d) -> exactRoom ka (i0K ka+(a-2)) (S d) g ->
 (L6K ka<=g)%N ->
 (seriesW ka g (S d) (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) (S d) g [] (finalPlanO o n h)) \/
  seriesT ka (leanGap ka (i0K ka+(a-2)) (S d) g) (S d) (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) (S d) g [] (finalPlanO o n h)) /\ (14<tokJ ka (i0K ka+(a-2)+2) (S d+2))%Z) /\
 1<=u /\ 2*S d+2*u<=cntA m o+2.
Proof.
 intros ka m k j d h a u L Count En Bad Full Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i0K ka+(a-2)=j /\ 2*S d<=firstIndex o h).
 { apply correct_dateO in L.
   unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - H K L Og ka;lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 rewrite <-Ei in Bad,Lg,V,En.
 set (i:=i0K ka+(a-2)) in *.
 assert (Ex:expOK i (2+S d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[apply V;lia|exact Ex|exact Bad]. }
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|unfold firstIndex in *;lia]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[(clear - U d i ka m;lia)|]. replace (S v-1) with v by (clear - A4 a;lia).
 pose proof (count_tight ka i (S d) _ _ v B D Ex H Price) as Ct.
 assert (Exp:expOK i (S d+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (S d+1))%Z).
 { replace (S d+1) with (2+d) by (clear - d;lia). exact (proj2 En). }
 destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) (S d)) as [Le|Lt].
 { left. exact (plan_seriesW ka _ _ v i (S d) g K B D Ct (or_introl Le) H Exp Pay C). }
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
 - right. unfold leanGap. exact (plan_seriesT ka _ _ v i (S d) g p K B D ltac:(lia) Tg (or_intror Full) H Exp Pay C).
 - left. exact (plan_seriesW ka _ _ v i (S d) g K B D Ct (or_intror Tg) H Exp Pay C).
Qed.
End lin3xm9_ser.

Module lin3xm9_tail.
(* CrossTwo on the line: from the slot to the finished trail, with the exact room of the closing gap in place of the price of a full head
   (lin3x75_room.finish_crossO_room). *)
Import lin3r_rules lin3k_phi lin3b2_rle lin3e221_loop lin3e451_pairs lin3e478_moves lin3e705_trail lin3b1_jump lin3e0_fastphi lin3e37_lean
 lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_place lin3e308_test lin3e326_tokens lin3e368_origin lin3e36_res lin3e36_resK lin3e115_entry
 lin3e92_inv lin3e83_law lin3e35_kap lin3e477_index lin3e478_seed lin3e478_ratio lin3f01_enter lin3f01_tight lin3h05_origin lin3e227_relay
 lin3e221_blocks lin3e224_class lin3e223_cycle lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem tail_twoL o n Q w l Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 ~enables ka (j+2) (S d) -> lin3v09_head.exactRoom ka (i0K ka+(a-2)) (S d) (N.of_nat (6*Lp (PK ka))) ->
 lin3e368_origin.slot n o h (S d) (Placed w) l (den Rr 0inf) c ->
 exists dst,c -[tm]->* dst /\
  tailAtO o n l h a (S d) (N.of_nat (6*Lp (PK ka))) (trainRuns (PK ka) w Rr) dst.
Proof.
 intros ka k j d h a L Count F Bad Full Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\
   i0K ka+(a-2)=j /\ a<=pairBase ka o k+10).
 { apply correct_dateO in L. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - H K L Og ka;lia. }
 destruct Facts as (I1 & A4 & X & Ei & Ea).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 rewrite <-Ei in Bad,Lg,V.
 set (i:=i0K ka+(a-2)) in *.
 assert (V1:valOKh ka i (S d+1)).
 { replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (placed_trailO o n h (S d) w l Rr c (pairBase ka o k+10) I1 F Ea ltac:(lia) V1 Sl) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[apply V;lia|exact Ex|exact Bad]. }
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 exact (lin3x75_room.finish_crossO_room o n l h a (S d) _ _ c A4 ltac:(lia) X N Ex Price Full Pay Start).
Qed.
End lin3xm9_tail.

Module lin3xt3_lcut.
(* One row (any index) that is paid at its first date, or unpaid there and paid at the next: crossed (odd date, lin3xb7_cut) or spent (date 2 mod 4,
   lin3xf4_cut). *)
Import Individual62 lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e570_ready lin3e525_tick
 lin3e569_track lin3e570_row lin3e664_prefix lin3e664_head lin3e665_align lin3e672_lean lin3e675_zero lin3e659_bound lin3e716_rear lin3e716_iter
 lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn lin3e9_unit lin3e9_inv.
Definition oneRow (P:nat) (g:nat->Z) (d:ldat) (r:Z) (h m mA:nat) (w:rowD) : Prop :=
 cutsL P g [(d,r)] h m mA [w] \/ lin3xb7_cut.cutsX P g [(d,r)] h m mA [w] \/ lin3xf4_cut.cutsU P g [(d,r)] h m mA [w].
Lemma one_rowK A P g d r h m mA w R t c : oneRow P g d r h m mA w -> visitsV P g mA A -> lin3i36_visit.overV A d r R h t c ->
 exists u fv T post dst,w=(d,r,u,m,fv) /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (runsZ (Pnx (dP d)) t R))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V O.
 assert (X:exists u fv ws' T post dst,[w]=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P [(d,r)]) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a))).
 { destruct C as [C|[C|C]].
   - exact (lin3w09_cut.cascade_bottomL d r [] P g h m mA [w] A R t c C V O).
   - exact (lin3xb7_cut.cross_bottomL d r [] P g h m mA [w] A R t c C V O).
   - exact (lin3xf4_cut.spent_bottomL d r [] P g h m mA [w] A R t c C V O). }
 destruct X as (u & fv & ws' & T & post & dst & E & X). injection E as -> <-. exists u,fv,T,post,dst. split;[reflexivity|exact X].
Qed.
(* The word a row holds: e = unpaid at its first date x = thirdDate h + q; then the row starts at S x with the lowered word *)
Definition dueOf (d:ldat) (r:Z) (x:nat) : lin3e257_budget.fields := if x mod 2 =? 1 then lin3w36_row.crossOf d r x else lin3xf4_cut.spentOf d r x.
Definition dueFront (q:nat) : lin3f27_link.front := match q with 0 => lin3f27_link.FV | _ => lin3f27_link.F1 end.
Lemma due_even d r h q : q=1 -> dueOf d r (lin3e565_seed.thirdDate h+q)=lin3xf4_cut.spentOf d r (lin3e565_seed.thirdDate h+q).
Proof. intros ->. unfold dueOf,lin3e565_seed.thirdDate. replace (9+4*h+1) with (0+(5+2*h)*2) by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.
Lemma due_odd d r h q : q=0 \/ q=2 -> dueOf d r (lin3e565_seed.thirdDate h+q)=lin3w36_row.crossOf d r (lin3e565_seed.thirdDate h+q).
Proof.
 unfold dueOf,lin3e565_seed.thirdDate. intros [->| ->];[replace (9+4*h+0) with (1+(4+2*h)*2) by lia|replace (9+4*h+2) with (1+(5+2*h)*2) by lia];rewrite Nat.Div0.mod_add;reflexivity.
Qed.
End lin3xt3_lcut.

Module lin3xt6_lnum.
(* The line's stop CrossThree by its number test, 160*1021 y < X <= 1280*1021 y (5/8 < R <= 5), with no condition on the head. The exit size is within 8
   of qeShort. *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e35_kap lin3e20_zone lin3e41_tow lin3e331_unit lin3e37_lean lin3e36_res lin3e36_resK
 lin3e137_cnt lin3e27_geo lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin
 lin3h92_meter lin3w11_tests lin3y01g_num lin3ex6u_base lin3e308_factor.
Local Open Scope nat_scope. Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque balanceAt pK lin3e35_kap.P0K Yq Z.pow lin3h92_meter.lastTurnL.
Theorem line_three_spec n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 160*1021*y<2^pK k -> 2^pK k<=5*256*1021*y ->
 stopSpec k (nextEight (indexO true Q+8)) (twoExtra (S (S (countO true Q)))) lin3e787_stop.CrossThree.
Proof.
 intros k Q y K FD Y A B.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K;lia) Lg) as (B1 & C1 & _).
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
  cbv beta iota zeta delta [stopSpec].
 rewrite !crossing_amount,merge_amount by (try (clear - K;lia);apply Vd;clear;lia).
 rewrite ?B1,?C1,U. clear - Y A B. generalize dependent (2^pK k). intros. lia.
Qed.
End lin3xt6_lnum.
