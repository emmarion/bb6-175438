(* 11 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e138_to_e758_atom e17_to_f74_low e184_to_e227_upper e185_to_e650_third
 e20_to_ex5_tie e221_to_e613_wide e232_to_e493_land e239_to_e506_start e246_to_h10_exit e252_to_e391_range e259_to_i38_budget e27_to_e28_merge
 e292_to_e624_price e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv
 e437_to_e566_core e445_to_i49_final e450_to_xi2_site e457_to_i08_pass e476_to_e683_wake e477_to_f03_head e491_to_e706_join e499_to_e512_hit
 e547_to_h17_limit e549_to_i12_two e565_to_exv_law e56_to_e57_ev e585_to_e684_depth e586_to_e762_edge e601_to_zh2_arm e619_to_zh0_arrive
 e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e714_to_x04_gap e72_to_e76_stop e732_to_v12_mid
 e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e74_to_e84_seq e756_to_i22_rear e774_to_xu8_good f17_to_h93_rows.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e786_good.
Import List lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_land lin3e38_lvl lin3e772_index lin3e9_inv lin3e774_third lin3e40_w3 lin3e40_l3
 lin3e786_digit.
Local Open Scope N_scope. Local Open Scope Z_scope.
Theorem second_good k x :
 let P:=PL k 2 in let h:=(k+7)%nat in
 (3<=k)%nat -> x mod mZ h=c3h k -> middle P x ->
 good P h (startT P x).
Proof.
 intros P h K R [Lo Hi].
 pose proof (P3_ka k K) as J. fold P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 pose proof (second_digit k x K R) as E.
 assert (D:digits P h (startT P x)) by exact (conj Size E).
 assert (A:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 assert (X:0<=startT P x).
 { destruct (Z_le_gt_dec 0 (startT P x));[lia|].
   pose proof (far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)).
   unfold startT,marginSize in *. lia. }
 split;[exact D|]. split;[exact X|].
 set (M:=scale (S (S h))). set (a:=chargeAt P (c3h k)).
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin3_K k K).
 destruct (scale_div (S (S h)) P ltac:(clear - J K M P Size a h;lia)) as [v V]. fold M in V.
 assert (F:startT P x= -a+(8*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold startT,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. clear - J K M M4 P R U a h;nia. }
 split.
 - exact (from_window P h a _ W X (ex_intro _ _ F)).
 - apply (from_window P h a _ W);[pose proof (scale_pos (S (S P)));(clear - F H M P X a h;lia)|].
   exists (8*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
End lin3e786_good.

Module lin3e786_test.
Import lin3e41_tow lin3e570_row lin3e573_order lin3e437_six lin3e554_source lin3e650_second lin3e653_start lin3e695_low lin3e550_first lin3e565_seed
 lin3e565_tail lin3e570_block lin3e596_link lin3e774_inside lin3e772_index lin3e774_residue lin3e786_switch lin3e786_good.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e544_head.rootShape lin3e558_idle.rootStock
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter initialUpper rowPrice secondToll.
Lemma phase_two x :
 9<=x -> (x mod 4=2 <-> x=S (thirdDate (thirdLength x))).
Proof.
 intro H. unfold thirdDate,thirdLength.
 pose proof (Nat.div_mod (x-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)).
 pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.mod_upper_bound x 4 ltac:(lia)). lia.
Qed.
Definition secondOK k :=
 let x:=horizonX k in let P:=dP (secondD k) in
 let y:=rowPrice (secondD k) (initialUpper k) x in
 (secondToll k || (x mod 2 =? 1) ||
  ((x mod 4 =? 2) && (15*chargeAt P y <=? 352*scale P)%Z))%bool.
Lemma second_train k :
 let d:=secondD k in let r:=initialUpper k in
 let x:=horizonX k in let y:=rowPrice d r x in
 6<=k -> (trainPrice d y <-> (15*chargeAt (dP d) y<=352*scale (dP d))%Z).
Proof.
 intros d r x y K. split;[intros (_ & H & _);exact H|intro B].
 pose proof (computed_second k K) as X. fold x in X.
 destruct (proj1 (second_loss k x K X)) as (D & Pos & L & _ & _).
 split.
 - pose proof (proj1 (price_bounds _ _ _ (regular_paid3 k x 0 ltac:(lia) X L))) as Nonneg.
   exact (Z.le_trans _ _ _ Nonneg (row_order d r 0 x D Pos ltac:(lia))).
 - split;[exact B|].
   exact (second_good k y ltac:(lia) (second_marks k x K X x (x/2) (le_n _) (le_n _))).
Qed.
Theorem second_decides k : 6<=k -> (secondOK k=true <-> secondTest k).
Proof.
 intro K. pose proof (proj1 (proj2 (second_before_root k _ ltac:(lia) (computed_second k K)))) as L.
 unfold secondOK,secondTest. cbv zeta.
 rewrite !Bool.orb_true_iff,Bool.andb_true_iff,!Nat.eqb_eq,Z.leb_le.
 rewrite (phase_two (horizonX k) ltac:(lia)).
 rewrite <-(second_train k K).
 destruct (secondToll k);intuition congruence.
Qed.
End lin3e786_test.

Module lin3f29_tail.
Import lin3e20_zone lin3e41_tow lin3e584_plan lin3e584_row lin3b2_rle String lin3e628_ratio lin3e626_kind.
Local Open Scope string_scope. Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Definition stableTail (t:bool) u r k z R :=
 let q:=S (Pnx (dP (profile k (S z)))) in
 let s:=nextKind (Swept t) r in let p:=nextSize (Swept t) u (altitude k (S z)) r in
 exists rho,rho<4 /\ stableSize s p q /\
 lin3e626_kind.suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf.
End Far.
End lin3f29_tail.

Module lin3f49_tail.
Import lin3e20_zone lin3e41_tow lin3e221_loop lin3e584_row lin3e756_wide lin3e762_edge String lin3e729_inner lin3e756_step lin3e786_fields
 lin3e786_test lin3e671_law lin3e696_law lin3e787_site lin3f29_tail lin3f47_edge lin3e738_exact lin3e640_stop lin3e628_ratio lin3e626_kind
 lin3e768_choose.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e786_switch.secondToll lin3e699_pin.measured.
Local Transparent siteAt.
Section Far. Context {ic:lin3e476_step.Far}.
Definition tenFull k z w :=
 let d:=profile k (S z) in let r:=originR k z in let q:=S (Pnx (dP d)) in
 exists s p v,stableSize s p q /\ payBand p q v /\ atTen d r 3 v w /\ exactTen d r 3 w /\ lastPrices d r 3.
(* The regular opening, for either far side: from the entry to row z's visit at date 10 *)
Theorem history_v n t u g r z h src :
 let k:=level n in k=z+7 -> Wide n t u g r z h src -> h<>Early ->
 exists c R w,src -[lin3r_rules.tm]->+ c /\
  lin3e636_base.clockState n (lin3e763_chain.windowRows k z) (dP (profile k (S z))) (lin3e570_row.rowIn (profile k (S z)) (originR k z)) R 10 w c /\
  tenFull k z w /\ stableTail t u r k z R.
Proof.
 intros k E W H.
 destruct (wide_age_ten_v _ _ _ _ _ _ _ _ E W H) as (c & P & rho & v & R & w & L & Pay & Tail & C & Ten & St & Ex).
 exists c,R,w. split;[exact P|]. split;[exact C|]. split.
 - do 2 eexists. exists v. exact (conj St (conj Pay (conj Ten Ex))).
 - exists rho. exact (conj L (conj St Tail)).
Qed.
End Far.
End lin3f49_tail.

Module lin3i08_ten.
Import lin3e653_start String lin3e786_fields lin3e671_law lin3e720_second lin3e730_pass lin3e786_switch lin3e223_place.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3f01_site.tailSite lin3e787_stop.chooseStop lin3e699_pin.measured
 lin3e696_law.rootCase lin3e716_rise.rootRear.
Local Transparent lin3e786_switch.secondOut.
Lemma second_row k C U :
 let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let x:=lin3e653_start.horizonX k in
 let m:=lin3e668_law.finalCall C in
 lin3e786_switch.secondToll k=true -> x<=m ->
 lin3e786_switch.secondOut k C U=
 lin3f27_link.rowRuns d r x (S m) (lin3e729_caller.returnFields d r x) U.
Proof.
 intros d r x m Toll L. unfold lin3e786_switch.secondOut. rewrite Toll.
 unfold lin3e720_second.secondTail,lin3e730_pass.rowBase,lin3e729_slots.oldSlots,lin3f27_link.rowRuns,
   lin3e766_roll.afterPasses. cbv zeta. fold d r x m.
 replace (S m-x) with (S (m-x)) by lia. cbn [lin3e716_iter.savedCount].
 replace (x+(m-x)) with m by lia. reflexivity.
Qed.
End lin3i08_ten.

Module lin3i48_shape.
Import lin3e20_zone lin3e41_tow lin3e570_row lin3e584_plan lin3e584_row lin3e756_wide lin3b2_rle lin3e653_start lin3e765_back lin3e767_four String
 lin3e671_law lin3e699_guard lin3e786_switch lin3e787_visit lin3e223_place lin3e257_measured lin3e259_index.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation rowD := lin3f27_fold.rowD.
Local Opaque lastTurn lastRear lin3f01_site.tailSite lin3e787_stop.chooseStop lin3e699_pin.measured lin3e786_test.secondOK lin3e696_law.rootCase
 lin3e716_rise.rootRear.
Definition secondRow k : rowD :=
 let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let x:=lin3e653_start.horizonX k in
 (d,r,x,S (lin3e668_law.finalCall (lin3e671_law.rootDate k)),lin3e729_caller.returnFields d r x).
Definition thirdRow k : rowD :=
 let d:=lin3e572_depth.desc (lin3e572_real.thirdData k 0) in let r:=lin3e572_depth.base (lin3e572_real.thirdData k 0) in
 (d,r,lin3e653_start.horizonY k,lin3e565_tail.thirdLength (lin3e653_start.horizonX k),
  lin3e729_caller.returnFields d r (lin3e653_start.horizonY k)).
Definition fourthRow k : rowD :=
 let d:=lin3e584_row.profile k 0 in let r:=lin3e584_plan.amount k 0 in
 (d,r,lin3e653_site.fourthAge k,lin3e565_tail.thirdLength (lin3e653_start.horizonY k),
  lin3e729_caller.returnFields d r (lin3e653_site.fourthAge k)).
Definition aboveRow k i : rowD :=
 let d:=lin3e584_row.profile k (S i) in let r:=lin3e584_plan.amount k (S i) in let m:=lin3e765_back.indexAge k i in
 let u:=lin3e653_find.limitAt d r m in (d,r,u,m,lin3e729_caller.returnFields d r u).
Fixpoint aboveRows k z : list rowD :=
 match z with 0=>[] | S i=>List.app (aboveRows k i) [aboveRow k i] end.
Definition rowsOf k z : list rowD := secondRow k::thirdRow k::fourthRow k::aboveRows k z.
Definition rootRow k : rowD :=
 (lowD k 3,lin3e504_hist.due k 0,lin3e671_law.rootDate k,S (S (lastTurn k)),
  lin3e720_land.slots k (lin3e671_law.rootDate k)).
Lemma liftP_S n : forall P,lin3f27_fold.liftP (S n) P=Pnx (lin3f27_fold.liftP n P).
Proof. induction n as [|n IH];intro P;[reflexivity|]. change (lin3f27_fold.liftP (S (S n)) P) with (lin3f27_fold.liftP (S n) (Pnx P)). rewrite IH. reflexivity. Qed.
Lemma scale_top k z : lin3f27_fold.liftP (3+z) (Pnx (upperP k))=dP (lin3e584_row.profile k (S z)).
Proof.
 induction z as [|z IH].
 - reflexivity.
 - replace (3+S z) with (S (3+z)) by lia. rewrite liftP_S,IH. reflexivity.
Qed.
End lin3i48_shape.

Module lin3i48_level.
Import List lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e257_measured lin3e259_index lin3e668_law lin3e695_law
 lin3e41_tow lin3e221_loop lin3b2_rle lin3e20_zone lin3e699_guard lin3e696_law lin3e671_law lin3e786_switch lin3e35_kap lin3e705_end lin3e504_hist
 lin3e137_cnt lin3e91_chain lin3e705_gate lin3e716_turn lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Lemma last_cons (A:Type) (l:list A) : forall a d, List.last (a::l) d=List.last l a.
Proof. induction l as [|b l IH];intros a d;[reflexivity|]. change (List.last (b::l) d=List.last (b::l) a). rewrite !IH. reflexivity. Qed.
Definition capW n i : Prop :=
 (lin3i08_pass.startMeter (S n) (Fb1R (S n))<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z.
End lin3i48_level.

Module lin3v05_end.
Import List lin3e41_tow lin3e221_loop lin3b2_rle lin3e20_zone lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Notation profile := lin3e584_row.profile.
Local Notation affordable := lin3e690_price.affordable.
Local Notation PlainB := lin3e626_kind.PlainB.
Local Notation DeathTrain := lin3e626_kind.DeathTrain.
Local Notation FrozenV := lin3e626_kind.FrozenV.
Local Notation Swept := lin3e626_kind.Swept.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP
 lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition Wk n z : lin3e756_step.sizes := fun t u => affordable (level n) z t u.
Definition jxOf n : Z := Z.of_nat (8*P0K (level (S n))+20).
Lemma limit_lin P a : a<=P -> 16*(a*P)<=lin3e714_train.limit P.
Proof.
 intro A. unfold lin3e714_train.limit. rewrite Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r _ _ P A). nia.
Qed.
Lemma tail_cases (t:bool) u r0 rho A q :
 2<=u -> r0<4 -> rho<4 ->
 let s:=nextKind (Swept t) r0 in let pp:=nextSize s (nextSize (Swept t) u A r0) q rho in
 (u+A+q<=pp+1 /\ pp<=u+A+q+3) /\
 (nextKind s rho=PlainB \/ nextKind s rho=DeathTrain \/ nextKind s rho=FrozenV).
Proof.
 intros U R0 Rh.
 assert (C0:r0=0 \/ r0=1 \/ r0=2 \/ r0=3) by (clear - R0;lia).
 assert (C1:rho=0 \/ rho=1 \/ rho=2 \/ rho=3) by (clear - Rh;lia).
 clear R0 Rh.
 destruct C0 as [->|[->|[->| ->]]];destruct C1 as [->|[->|[->| ->]]];destruct t;
  cbv beta iota zeta delta [lin3e476_step.far_plain lin3e626_kind.nextKind lin3e626_kind.nextSize Nat.eqb Nat.even negb lin3e605_split.farSize
   lin3e366_train.sizeD lin3e233_train.z3 lin3e292_choose.sizeAt lin3e292_choose.heightAt lin3e292_choose.widthAt
   lin3e292_end.extent];
  (split;[lia|first [left;reflexivity|right;left;reflexivity|right;right;reflexivity]]).
Qed.
Lemma tail_any (t:bool) u r0 rho A q :
 2<=u -> rho<4 ->
 let s:=nextKind (Swept t) r0 in let pp:=nextSize s (nextSize (Swept t) u A r0) q rho in
 (u+A+q<=pp+1 /\ pp<=u+A+q+3) /\
 (nextKind s rho=PlainB \/ nextKind s rho=DeathTrain \/ nextKind s rho=FrozenV).
Proof.
 intros U Rh.
 assert (X:exists r',r'<4 /\ nextKind (Swept t) r0=nextKind (Swept t) r' /\
   nextSize (Swept t) u A r0=nextSize (Swept t) u A r').
 { destruct r0 as [|[|n]];[exists 0|exists 1|exists 2];(split;[lia|]);destruct t;split;reflexivity. }
 destruct X as (r' & R4 & E1 & E2). cbv zeta. rewrite E1,E2. exact (tail_cases t u r' rho A q U R4 Rh).
Qed.
Lemma end_arith (T p0 F z q' u pp A1 D0 p1 az a2 d1 lim:nat) :
 368*F=3*p0+11 -> 1024*(2*p0+2)<=T -> z+7<=p0 ->
 A1+3*p0=2*T+z+2 -> D0+3*p0+2=T+z -> p1=4*p0+11 ->
 az+3*p1=2*(T+2*F)+z+1 -> a2+3*p1=2*(16*T+40+32*F)+S z+2 -> d1+3*p1+2=16*T+40+32*F+S z ->
 2*T<=q'<=16*T -> D0+19<=u -> u+4<=A1 ->
 u+A1+(4*T+8)<=pp<=u+A1+(4*T+8)+4 -> 16*(4*pp)<=lim ->
 let Cc:=4*T+8 in let Pc:=2*Cc+4 in let qf:=q'+5+3*T+9+Cc+3 in
 (128<=pp /\ pp+2<=Pc /\ 64<=qf /\ qf+pp+5<=lim) /\
 qf+16<=a2 /\ 66<=qf /\ Pc+8<=a2 /\ 8*p1+20+10<=Pc /\
 8*p1+20+10+16<=qf+pp+4 /\
 az+100<=qf /\ az+80<=qf+pp+4-17 /\ az+80<=qf+pp+2-17 /\
 d1+3<=qf+pp+4-17 /\ d1+3<=qf+pp+5-16 /\ qf+pp+5+5<=a2 /\
 S p1<=qf+pp+3 /\ d1+20<=qf+pp+2 /\ 4<=pp.
Proof. intros. cbv zeta. repeat split;lia. Qed.
Lemma end_more n z q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let qf:=q'+5+3*T+9+Cc+3 in let A1:=altitude k (S z) in
 k=z+7 -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 altitude (S k) (S z)+100<=qf /\ altitude (S k) (S z)+80<=qf+pp+4-17 /\ altitude (S k) (S z)+80<=qf+pp+2-17.
Proof.
 intros k T Cc qf A1 K Q Lo Hi Pw.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT & _ & _ & Hz & _ & P1 & E0 & _ & _). cbv zeta in HF,HT,E0. fold T in HF,HT,E0.
 pose proof (lin3v05_band.alt_closed k z) as HA. fold T A1 in HA.
 pose proof (lin3v05_band.alt_closed (S k) z) as Haz.
 assert (E1:dP (profile (S k) (S z))=Pnx (dP (profile (S k) z))) by (rewrite !lin3e684_depth.price_at;reflexivity).
 rewrite E1,E0 in Haz. unfold qf,Cc,Pnx in *. fold T in Haz.
 set (Y:=altitude (S k) (S z)) in *. set (p1:=P0K (S k)) in *. set (p0:=P0K k) in *. set (W:=4^(5+z)) in *.
 clearbody Y p1 p0 T A1 W. clear -HF HT Hz P1 HA Haz Q Pw. lia.
Qed.
Lemma end_facts n z q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let Pc:=PEof Cc in
 let qf:=q'+5+3*T+9+Cc+3 in let A1:=altitude k (S z) in
 let p1:=P0K (S k) in let az:=altitude (S k) z in let a2:=altitude (S k) (S (S z)) in let d1:=dbAt (S k) (S z) in
 k=z+7 -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 (128<=pp /\ pp+2<=Pc /\ 64<=qf /\ qf+pp+5<=lin3e714_train.limit pp) /\
 qf+16<=a2 /\ 66<=qf /\ Pc+8<=a2 /\ 8*p1+20+10<=Pc /\
 8*p1+20+10+16<=qf+pp+4 /\
 az+100<=qf /\ az+80<=qf+pp+4-17 /\ az+80<=qf+pp+2-17 /\
 d1+3<=qf+pp+4-17 /\ d1+3<=qf+pp+5-16 /\ qf+pp+5+5<=a2 /\
 S p1<=qf+pp+3 /\ d1+20<=qf+pp+2 /\ 4<=pp.
Proof.
 intros k T Cc Pc qf A1 p1 az a2 d1 K Q Lo Hi Pw.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT & _ & _ & Hz & _ & P1 & E0 & _ & E2). cbv zeta in HF,HT,E0,E2. fold T in HF,HT,E0,E2.
 pose proof (lin3v05_band.alt_closed k z) as HA. fold T A1 in HA.
 pose proof (lin3v05_band.db_closed k z) as HD. fold T in HD.
 pose proof (lin3v05_band.alt_here (S k) z) as Haz. rewrite E0 in Haz. fold az p1 in Haz.
 pose proof (lin3v05_band.alt_closed (S k) (S z)) as Ha2. rewrite E2 in Ha2. fold a2 p1 in Ha2.
 pose proof (lin3v05_band.db_closed (S k) (S z)) as Hd1. rewrite E2 in Hd1. fold d1 p1 in Hd1.
 fold p1 in P1.
 assert (P4:4<=pp) by (unfold Cc,Pnx in Pw;lia).
 pose proof (limit_lin pp 4 P4) as Lim.
 unfold Cc,Pnx in Pw.
 pose proof (end_arith T (P0K k) (4^(5+z)) z q' u pp A1 (dbAt k z) p1 az a2 d1 (lin3e714_train.limit pp)
   HF HT Hz HA HD P1 Haz Ha2 Hd1 Q Lo Hi Pw Lim) as R.
 cbv zeta in R. unfold qf,Pc,Cc,PEof,Pnx. exact R.
Qed.
Theorem ice_exp n : 3<=n -> lin3i22_rear.iceExp (S n) (jxOf n).
Proof.
 intro N. unfold lin3i22_rear.iceExp,jxOf.
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(lia)) as S1.
 replace (S n+4) with (level (S n)) in S1 by (unfold level;lia).
 rewrite (lin3e84_seq.lp_S (S n)).
 replace (S (S (S n))+2) with (level (S n)) by (unfold level;lia).
 revert S1. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))),(P0K (level (S n))). intros a b S1. lia.
Qed.
Lemma paid_any n e : 3<=n -> 8*P0K (level (S n))+20+10+16<=e -> lin3e740_test.paidEnd (S n) e.
Proof.
 intros N H. unfold lin3e740_test.paidEnd. rewrite lin3e93_sweep.p4_eq.
 destruct (ice_exp n N) as (A & B & C).
 refine (Z.le_trans _ _ _ (lin3e742_level.credit_limit (S n) (jxOf n) A B C) _).
 unfold jxOf. clear - H. apply Z.pow_le_mono_r;lia.
Qed.
Theorem end_plain n z (R:list run) q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let A1:=altitude k (S z) in
 k=z+7 -> 0<=z -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 lin3e626_kind.suffix PlainB pp=den R 0inf ->
 lin3i08_kind.endKind n (S z) false (Wk (S n) (S z)) R (PEof Cc) (q'+5+3*T+9+Cc+3).
Proof.
 intros k T Cc A1 K Z Q Lo Hi Pw Sf.
 destruct (end_facts n z q' u pp K Q Lo Hi Pw) as (Room & U & Q66 & PcA & PcL & E4 & A3q & F4 & F2 & D4 & D5 & H5 & P0 & Lw & _).
 fold k T Cc A1 in Room,U,Q66,PcA,PcL,E4,A3q,F4,F2,D4,D5,H5,P0,Lw.
 assert (N:3<=n) by (unfold k,level in K;lia).
 unfold lin3i08_kind.endKind. cbv zeta. change (level (S n)) with (S k).
 split;[exact U|]. exists pp. split;[exact Room|]. left. unfold lin3e741_train.bareEnd.
 split;[clear - N;lia|]. split;[exact (paid_any n _ N E4)|]. split.
 { apply (lin3e721_fund.reserve_depth (S n) true _ (S z));change (level (S n)) with (S k);
    [clear - K;lia|clear;lia|clear - K;lia|]. rewrite <-lin3e476_entries.reserve_true. exact (proj1 (proj2 (end_more n z q' u pp K Q Lo Hi Pw))). }
 split;[exact Sf|]. split.
 { unfold lin3e769_width.sweepRoom,lin3e757_bound.ceiling. cbv zeta. change (level (S n)) with (S k).
   rewrite <-lin3e476_entries.reserve_true.
   split;[clear - K;lia|]. split;[exact D4|]. split;[clear - H5;lia|exact PcA]. }
 unfold Wk. change (level (S n)) with (S k). apply lin3v05_band.inner_closed. clear - Lw H5. lia.
Qed.
Theorem end_train n z (R:list run) q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let A1:=altitude k (S z) in
 k=z+7 -> 0<=z -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 lin3e626_kind.suffix DeathTrain pp=den R 0inf ->
 lin3i08_kind.endKind n (S z) false (Wk (S n) (S z)) R (PEof Cc) (q'+5+3*T+9+Cc+3).
Proof.
 intros k T Cc A1 K Z Q Lo Hi Pw Sf.
 destruct (end_facts n z q' u pp K Q Lo Hi Pw) as (Room & U & Q66 & PcA & PcL & E4 & A3q & F4 & F2 & D4 & D5 & H5 & P0 & Lw & _).
 fold k T Cc A1 in Room,U,Q66,PcA,PcL,E4,A3q,F4,F2,D4,D5,H5,P0,Lw.
 assert (N:3<=n) by (unfold k,level in K;lia).
 unfold lin3i08_kind.endKind. cbv zeta. change (level (S n)) with (S k).
 split;[exact U|]. exists pp. split;[exact Room|]. right. exists (S z). unfold lin3e740_train.endSize.
 split;[clear - K;lia|]. split;[clear;lia|]. split;[clear - K;lia|]. split;[exact (proj1 (end_more n z q' u pp K Q Lo Hi Pw))|].
 split;[apply (paid_any n _ N);change (level (S n)) with (S k);clear - E4;lia|]. split;[exact Sf|]. split.
 { unfold lin3e769_width.sweepRoom,lin3e757_bound.ceiling. cbv zeta. change (level (S n)) with (S k).
   rewrite <-lin3e476_entries.reserve_false.
   split;[clear - K;lia|]. split;[exact D5|]. split;[exact H5|exact PcA]. }
 unfold Wk. change (level (S n)) with (S k). apply lin3v05_band.inner_closed. clear - Lw H5. lia.
Qed.
Theorem end_ice n z q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let A1:=altitude k (S z) in
 k=z+7 -> 0<=z -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 lin3i22_rear.iceArithG (S n) (jxOf n) (S z) false (PEof Cc) (q'+5+3*T+9+Cc+3) pp.
Proof.
 intros k T Cc A1 K Z Q Lo Hi Pw.
 destruct (end_facts n z q' u pp K Q Lo Hi Pw) as (Room & U & Q66 & PcA & PcL & E4 & A3q & F4 & F2 & D4 & D5 & H5 & P0 & Lw & _).
 fold k T Cc A1 in Room,U,Q66,PcA,PcL,E4,A3q,F4,F2,D4,D5,H5,P0,Lw.
 unfold lin3i22_rear.iceArithG. cbv zeta. change (level (S n)) with (S k).
 split;[reflexivity|]. split;[clear;lia|]. split;[clear - K;lia|]. split;[exact U|]. split;[exact Room|].
 split;[exact Q66|]. split;[unfold jxOf;change (level (S n)) with (S k);clear - PcL;lia|]. split;[exact PcA|].
 split;[clear - H5;lia|]. split;[exact P0|]. split.
 { replace (S k-8) with z by (clear - K;lia). exact (proj2 (proj2 (end_more n z q' u pp K Q Lo Hi Pw))). }
 apply lin3v05_band.inner_closed. clear - Lw H5. lia.
Qed.
Theorem cap_step n i : 3<=n -> Nat.odd (S n)=true -> lin3i48_level.capW n i.
Proof. intros N O. unfold lin3i48_level.capW. apply lin3i18_cap.start_cap_level;[lia|exact O]. Qed.

Definition entW (n0 z:nat) (dst:Q*tape) : Prop :=
 (exists b v T I,Wk (S n0) z b v /\ lin3e756_wide.Wide (S n0) b v (lin3e681_map.outGap (S n0) b v T I) (lin3e681_map.outDigit b T I) z (lin3e769_width.outputRoute z false) dst) \/
 (exists u gd,(lin3e756_wide.Wide (ic:=true)) (S n0) true u gd (gd mod 4) z lin3e756_wide.Inner dst).
Lemma entW_next n0 z dst : lin3i22_rear.nextAt n0 z false (Wk (S n0) z) dst -> entW n0 z dst.
Proof. intros [(b & v & T & I & B & _ & W)|(u & gd & _ & W)];[left;exists b,v,T,I;exact (conj B W)|right;exists u,gd;exact W]. Qed.
End lin3v05_end.

Module lin3v05_step.
Import List lin3e257_measured lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e35_kap.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Theorem limit_top k z : k=z+7 -> 48*dP (profile k (S z))<=lin3e714_train.limit (Pnx (PK k)).
Proof.
 intro K. destruct (lin3v05_band.top_facts k z K) as (HF & _ & _ & L2 & _). cbv zeta in HF,L2.
 assert (A:4^(5+z)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (lin3v05_end.limit_lin (Pnx (PK k)) (4^(5+z)) A) as L.
 assert (B:3*(2*P0K k+5)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (Nat.mul_le_mono_l _ _ (4^(5+z)) B) as M.
 rewrite Nat.mul_assoc,(Nat.mul_comm (4^(5+z)) 3),<-Nat.mul_assoc in M.
 revert L2 L M. generalize (lin3e714_train.limit (Pnx (PK k))),(4^(5+z)*Pnx (PK k)),(4^(5+z)*(2*P0K k+5)),
  (dP (profile k (S z))). intros. lia.
Qed.
Definition rootBand n z : Prop :=
 let k:=level n in 3*rootDate k+k+30<=10*4^(5+z) /\ 2*4^(5+z)<=rootDate k.
Definition growCap n z : Prop :=
 let k:=level n in
 lin3f27_fold.rowsGrow (lin3i48_shape.rootRow k::lin3i48_shape.rowsOf k z)<=
  (S (S (lastTurn k))-rootDate k)*(dP (lowD k 3)+3)+8*dP (profile k (S z)).
Lemma odd_two n : (n+4) mod 4=2 -> Nat.odd (S n)=true.
Proof.
 intro H. pose proof (Nat.div_mod_eq (n+4) 4) as E. rewrite H in E.
 apply Nat.odd_spec. exists (2*((n+4)/4)-1). revert E. generalize ((n+4)/4). intros a E. lia.
Qed.
End lin3v05_step.

Module lin3i30_ice.
Import lin3e20_zone lin3e41_tow lin3e584_plan lin3e584_row lin3e756_wide lin3e626_kind lin3b2_rle lin3e605_split String lin3e690_price.
Local Open Scope string_scope. Local Open Scope nat_scope.
Definition iceDigit (r0:nat) : nat := if Nat.eqb r0 1 then 2 else 0.
Theorem ice_stable_orig u r0 k z (R:list run) :
 1<=u -> lin3f29_tail.stableTail (ic:=true) true u r0 k z R ->
 lin3f29_tail.stableTail true (S u) (iceDigit r0) k z R.
Proof.
 unfold lin3f29_tail.stableTail. generalize (S (Pnx (dP (lin3e584_row.profile k (S z))))) (lin3e584_plan.altitude k (S z)).
 intros q e U (rho & Lo & Sz & Eq). exists rho. split;[exact Lo|]. revert Sz Eq.
 assert (N1:lin3e626_kind.nextKind (ic:=true) (lin3e626_kind.Swept true) r0=lin3e626_kind.nextKind (lin3e626_kind.Swept true) (iceDigit r0))
   by (unfold iceDigit,lin3e626_kind.nextKind,lin3e476_step.far_plain;destruct (Nat.eqb r0 1);reflexivity).
 assert (N2:lin3e626_kind.nextSize (ic:=true) (lin3e626_kind.Swept true) u e r0=lin3e626_kind.nextSize (lin3e626_kind.Swept true) (S u) e (iceDigit r0))
   by (unfold iceDigit,lin3e626_kind.nextSize,lin3e605_split.farSize,lin3e476_step.far_plain;destruct (Nat.eqb r0 1);cbn [Nat.eqb];clear - U;lia).
 rewrite N1,N2. assert (K:lin3e626_kind.nextKind (lin3e626_kind.Swept true) (iceDigit r0)=lin3e626_kind.FrozenV \/
   lin3e626_kind.nextKind (lin3e626_kind.Swept true) (iceDigit r0)=lin3e626_kind.DeathTrain)
   by (unfold iceDigit,lin3e626_kind.nextKind,lin3e476_step.far_plain;destruct (Nat.eqb r0 1);[left|right];reflexivity).
 cbv zeta. destruct K as [-> | ->];intros Sz Eq;(split;[exact Sz|]);revert Eq;
  unfold lin3e626_kind.nextKind,lin3e626_kind.nextSize;[destruct (Nat.even rho)|];exact (fun H=>H).
Qed.
Lemma ice_positive n u g r z (src:Q*tape) :
 (lin3e756_wide.Wide (ic:=true)) n true u g r z lin3e756_wide.Inner src -> 1<=u.
Proof.
 intros [_ (_ & _ & Af & _)].
 unfold lin3e690_price.affordable,lin3e690_price.lowAt in Af. clear - Af. lia.
Qed.
End lin3i30_ice.

Module lin3v10_fold.
Import List lin3e257_measured lin3e259_index lin3e668_law lin3e695_law lin3e41_tow lin3b2_rle lin3e699_guard lin3e671_law lin3e787_visit
 lin3e786_switch lin3e504_hist lin3e716_iter.
Local Open Scope nat_scope.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn lastRear lin3e712_rest.previousGaps
 secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma marker_half C : mk2 C<=C/2+1.
Proof.
 unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
 pose proof (Nat.div_mod_eq (C+1) 2). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia.
Qed.
End lin3v10_fold.
