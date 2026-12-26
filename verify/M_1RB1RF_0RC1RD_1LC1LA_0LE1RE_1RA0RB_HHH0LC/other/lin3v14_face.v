From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_plan lin3e584_row lin3e626_kind lin3e671_law lin3e687_row lin3e690_price lin3e714_train lin3e716_iter lin3e720_land lin3e729_slots lin3e756_wide lin3e768_choose lin3e769_width lin3e785_join lin3e787_site lin3e93_sweep lin3f27_fold lin3f27_link lin3f49_tail lin3h97_link lin3i03_meter lin3i08_join lin3i08_kind lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v11_loose lin3v11_rear lin3v11_tielevel lin3v13_link.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e35_kap lin3e787_site lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e787_site lin3e716_iter lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Notation Swept := lin3e626_kind.Swept.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Definition passed n (M:Z) (fr:lin3f27_link.front) (qe mm h:nat) (X:list run) (c:Q*tape) : Prop :=
 let m:=S n in let k:=level n in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let v:=lin3e720_land.slots k C in
 lin3i03_meter.metAt M m (lin3h97_link.frontS 9 (upperP k) fr (qe+lin3e716_iter.savedCount d r C h (mm-C)))
  (den (lin3e716_iter.rearAfter d r C h (mm-C) (lin3e729_slots.slotRuns (dP d) v X))) c.
Definition stopPass n z (M:Z) (fr:lin3f27_link.front) (qe mm h:nat) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall U w (R:list run) (c:Q*tape),siteAt n U c ->
  U=lin3f27_fold.rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R) ->
  exists mid,c -[tm]->+ mid /\
   passed n M fr qe mm h (lin3f27_fold.rowsRuns (lin3i48_shape.rowsOf k z) (runsZ T w R)) mid.
Definition rootRowF k mm : lin3f27_fold.rowD :=
 (lowD k 3,lin3e504_hist.due k 0,rootDate k,mm,lin3e720_land.slots k (rootDate k)).
Definition guardsF n z (fr:lin3f27_link.front) (qe mm h lo hi HI:nat) (fs:list gfront) : Prop :=
 let k:=level n in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let v:=lin3e720_land.slots k C in
 let f1:=lin3i42_link.botG (lin3f27_link.FE,3) v in
 C<mm /\ h<=C/2+1 /\ fr<>lin3f27_link.FV /\
 lin3v13_link.rowGuardV 9%Z d r C h mm v (fr,3) (lo+2*(3+z)+1) hi /\
 lin3v11_tielevel.okL2 10%Z (Pnx (upperP k)) f1 lo HI (lin3i48_shape.rowsOf k z) fs /\
 hi+lin3f27_link.rowGrow d r C mm+lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)<=HI /\
 lo+2*(3+z)+1<=qe<=hi /\
 fst (List.last fs f1)=lin3f27_link.F1.
Definition winF n z (qe mm q':nat) : Prop :=
 let k:=level n in let ws:=rootRowF k mm::lin3i48_shape.rowsOf k z in
 qe+lin3i42_low.rowsLowG ws<=q'+2*(3+z)+1 /\ q'<=qe+lin3f27_fold.rowsGrow ws.
Definition frontF n z (qe mm:nat) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall q',winF n z qe mm q' -> 2*T<=q'<=16*T.
Definition shapeF n z : Prop :=
 let k:=level n in
 lin3e768_choose.extra k=false /\
 lin3i48_shape.rowOK (lin3i48_shape.thirdRow k) /\ lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) /\
 forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i).
Definition capF n i (M:Z) : Prop := (M<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z.
Theorem route_top n z M fr qe mm h w (R:list run) (mid:Q*tape) lo hi HI fs :
 let m:=S n in let k:=level n in let T:=dP (profile k (S z)) in
 guardsF n z fr qe mm h lo hi HI fs ->
 passed n M fr qe mm h (lin3f27_fold.rowsRuns (lin3i48_shape.rowsOf k z) (runsZ T w R)) mid ->
 exists dst q' b,mid -[tm]->* dst /\ winF n z qe mm q' /\
  lin3i44_tape.atGM M m (13+Z.of_nat z) T (lin3f27_link.F1,b) q' (runsZ T w R) dst.
Proof.
 intros m k T (Cm & Hh & Nf & G1 & Ok & Hi & Qw & Fl) At.
 unfold passed in At. cbv zeta in At. fold m k in At,Cm,Hh,G1,Ok,Hi,Qw,Fl.
 set (ws:=lin3i48_shape.rowsOf k z) in *.
 assert (Len:length ws=3+z) by (apply lin3i48_shape.rows_len).
 destruct (lin3v11_tielevel.okL2_ok ws fs _ _ _ lo
   (hi+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (rootDate k) mm) HI Ok ltac:(lia)) as (Rest & Fr).
 rewrite <-Len in G1,Qw.
 change (upperP k) with (upperP (S m+2)) in At,Rest.
 destruct (lin3v13_link.met_front_rowsV2 M m fr qe _ _ _ h mm _ ws lo hi (runsZ T w R) mid (lin3i08_join.root_scale k)
   Cm Hh Nf G1 Rest Qw At) as (dst & q' & Go & B1 & B2 & B3 & End).
 rewrite Fr in End.
 destruct (List.last fs _) as [ff bb] eqn:El. cbn [fst] in Fl. subst ff.
 rewrite Len in End,B3. change (upperP (S m+2)) with (upperP k) in End.
 rewrite lin3i48_shape.scale_top in End. fold T in End.
 replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by lia.
 exists dst,q',bb. split;[exact Go|]. split;[|exact End].
 unfold winF,rootRowF. cbv zeta. fold k ws. split;[exact B3|exact B2].
Qed.
Lemma top_any n z q' :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in
 k=z+7 -> (Z.of_nat z+16<=1073741824)%Z -> 2*T<=q'<=16*T ->
 64<=q' /\ T+40<=q'+5 /\ q'+5+3*T+12<=lin3e714_train.limit T /\
 lin3v11_loose.looseRoomG (13+Z.of_nat z+2) Cc (q'+5+3*T+9).
Proof.
 intros k T Cc K Z Q. unfold Cc,T,k in *.
 destruct (lin3v05_band.top_facts (level n) z K) as (_ & HT & _). cbv zeta in HT.
 revert Q HT. generalize (dP (profile (level n) (S z))),(P0K (level n)). intros T0 p0 Q HT.
 pose proof (lin3v05_end.limit_lin T0 2 ltac:(clear - HT;lia)) as L1.
 pose proof (lin3v05_end.limit_lin (Pnx T0) 1 ltac:(unfold Pnx;clear;lia)) as L2.
 unfold lin3v11_loose.looseRoomG. unfold Pnx in *. repeat split;lia.
Qed.
Lemma end_any n z q' (t:bool) u r0 :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in
 k=z+7 -> 1<=z -> 2*T<=q'<=16*T -> Wk n z t u ->
 lin3i22_rear.endArithG n z (jxOf n) (S z) false (Wk (S n) (S z)) t u r0 (PEof Cc) (q'+5+3*T+9+Cc+3).
Proof.
 intros k T Cc K Z Q Bin. unfold Cc,T,k in *.
 apply lin3v05_band.inner_closed in Bin. destruct Bin as [Lo Hi].
 assert (Lo':dbAt (level n) z+19<=u) by (clear - Lo;destruct t;lia).
 assert (Hi':u+4<=altitude (level n) (S z)) by (clear - Hi;destruct t;lia).
 unfold lin3i22_rear.endArithG. cbv zeta. intros rho Rh St.
 destruct (lin3v05_end.tail_any t u r0 rho (altitude (level n) (S z)) (S (Pnx (dP (profile (level n) (S z))))) ltac:(clear - Lo';lia) Rh)
   as ((P1 & P2) & Kd). cbv zeta in P1,P2,Kd.
 set (pp:=nextSize (nextKind (Swept t) r0) (nextSize (Swept t) u (altitude (level n) (S z)) r0)
   (S (Pnx (dP (profile (level n) (S z))))) rho) in *.
 assert (Pw:u+altitude (level n) (S z)+Pnx (dP (profile (level n) (S z)))<=pp<=
   u+altitude (level n) (S z)+Pnx (dP (profile (level n) (S z)))+4) by (clear - P1 P2;lia).
 clearbody pp.
 destruct Kd as [Kd|[Kd|Kd]];rewrite Kd;cbv beta iota.
 - intros R Sf. exact (lin3v05_end.end_plain n z R q' u pp K Z Q Lo' Hi' Pw Sf).
 - intros R Sf. exact (lin3v05_end.end_train n z R q' u pp K Z Q Lo' Hi' Pw Sf).
 - exact (lin3v05_end.end_ice n z q' u pp K Z Q Lo' Hi' Pw).
Qed.
Lemma end_ice_any n z q' u p (R:list run) :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in
 let e:=lin3e584_plan.altitude k (S z) in
 k=z+7 -> 1<=z -> 2*T<=q'<=16*T -> lin3e690_price.affordable k z true u ->
 u+e+S Cc+2<=p<=u+e+S Cc+3 ->
 (lin3e626_kind.suffix lin3e626_kind.PlainB p=den R 0inf \/ lin3e626_kind.suffix lin3e626_kind.DeathTrain p=den R 0inf) ->
 lin3i08_kind.endKind n (S z) false (Wk (S n) (S z)) R (PEof Cc) (q'+5+3*T+9+Cc+3).
Proof.
 intros k T Cc e K Z Q Bin Pp Sf. unfold e,Cc,T,k in *.
 apply lin3v05_band.inner_closed in Bin. destruct Bin as [Lo Hi].
 assert (Pw:u+altitude (level n) (S z)+Pnx (dP (profile (level n) (S z)))<=p<=
   u+altitude (level n) (S z)+Pnx (dP (profile (level n) (S z)))+4) by (clear - Pp;lia).
 destruct Sf as [Sf|Sf].
 - exact (lin3v05_end.end_plain n z R q' u p K Z Q ltac:(clear - Lo;lia) ltac:(clear - Hi;lia) Pw Sf).
 - exact (lin3v05_end.end_train n z R q' u p K Z Q ltac:(clear - Lo;lia) ltac:(clear - Hi;lia) Pw Sf).
Qed.
Theorem face_next n z M fr qe mm h (t:bool) u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 shapeF n z -> stopPass n z M fr qe mm h -> guardsF n z fr qe mm h lo hi HI fs -> frontF n z qe mm ->
 capF n (S z) M ->
 Wk n z t u -> c0 -[tm]->+ c -> siteAt n U c ->
 lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Bi Start Site Info.
 destruct (lin3i48_shape.info_shape k t u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_top n z M fr qe mm h w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 destruct (lin3v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Ek N4 ltac:(lia)
   Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(lia)) (end_any n z q' t u r0 Ek Z1 Q Bi) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_next_ice n z M fr qe mm h u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 shapeF n z -> stopPass n z M fr qe mm h -> guardsF n z fr qe mm h lo hi HI fs -> frontF n z qe mm ->
 capF n (S z) M ->
 lin3e690_price.affordable k z true u -> c0 -[tm]->+ c -> siteAt n U c ->
 lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Af Start Site Info.
 destruct (lin3i48_level.info_shape_ice k u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_top n z M fr qe mm h w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 assert (U1:1<=u).
 { unfold lin3e690_price.affordable,lin3e690_price.lowAt in Af. clear - Af. lia. }
 destruct (lin3i21_kind.ice_rear_any u r0 k z R U1 Ek St) as (p & Wp & Sf).
 destruct (lin3v11_rear.top_next_regularA (13+Z.of_nat z) M n z (S z) (Wk (S n) (S z)) w R q' b e Ek ltac:(lia)
   Full Q1 Q2 Uq Room (end_ice_any n z q' u p R Ek Z1 Q Af Wp Sf) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_step n0 z M fr qe mm h (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3i48_level.entryW n z -> shapeF n z ->
 stopPass n z M fr qe mm h -> guardsF n z fr qe mm h lo hi HI fs -> frontF n z qe mm -> capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k Ek N4 Z1 Zc (EP & S2 & RC) Sh Pass Gd Fr Cap Start Nx.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (lin3f49_tail.entry_to_site_v n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   destruct (face_next n z M fr qe mm h b v _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Bv
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3i14_f49_tail.entry_to_site_v n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (face_next_ice n z M fr qe mm h u _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Af
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
Qed.
