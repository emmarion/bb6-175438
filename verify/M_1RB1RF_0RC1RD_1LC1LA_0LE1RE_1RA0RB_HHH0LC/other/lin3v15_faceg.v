From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e699_guard lin3e716_iter lin3e729_slots lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e787_site lin3e787_visit lin3f27_fold lin3f27_link lin3f49_tail lin3h97_link lin3i03_meter lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v14_cross lin3v14_face lin3v15_empty.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Definition passedG n (M:Z) (fr:lin3f27_link.front) (qe u0:nat) (sv:lin3e257_budget.fields) (mm h:nat) (X:list run) (c:Q*tape) : Prop :=
 let m:=S n in let k:=level n in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 lin3i03_meter.metAt M m (lin3h97_link.frontS 9 (upperP k) fr (qe+lin3e716_iter.savedCount d r u0 h (mm-u0)))
  (den (lin3e716_iter.rearAfter d r u0 h (mm-u0) (lin3e729_slots.slotRuns (dP d) sv X))) c.
Definition stopPassG n z (M:Z) (fr:lin3f27_link.front) (qe u0:nat) (sv:lin3e257_budget.fields) (mm h:nat) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall U w (R:list run) (c:Q*tape),siteAt n U c ->
  U=lin3f27_fold.rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R) ->
  exists mid,c -[tm]->+ mid /\
   passedG n M fr qe u0 sv mm h (lin3f27_fold.rowsRuns (lin3i48_shape.rowsOf k z) (runsZ T w R)) mid.
Definition guardsFG n z (fr:lin3f27_link.front) (qe u0:nat) (sv:lin3e257_budget.fields) (mm h lo hi HI:nat) (fs:list gfront) : Prop :=
 let k:=level n in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let f1:=lin3i42_link.botG (lin3f27_link.FE,3) sv in
 u0<mm /\ h<=u0/2+1 /\ fr<>lin3f27_link.FV /\
 lin3v13_link.rowGuardV 9%Z d r u0 h mm sv (fr,3) (lo+2*(3+z)+1) hi /\
 lin3v11_tielevel.okL2 10%Z (Pnx (upperP k)) f1 lo HI (lin3i48_shape.rowsOf k z) fs /\
 hi+lin3f27_link.rowGrow d r u0 mm+lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)<=HI /\
 lo+2*(3+z)+1<=qe<=hi /\
 fst (List.last fs f1)=lin3f27_link.F1.
Definition winFG n z (qe u0:nat) (sv:lin3e257_budget.fields) (mm q':nat) : Prop :=
 let k:=level n in let ws:=(lowD k 3,lin3e504_hist.due k 0,u0,mm,sv)::lin3i48_shape.rowsOf k z in
 qe+lin3i42_low.rowsLowG ws<=q'+2*(3+z)+1 /\ q'<=qe+lin3f27_fold.rowsGrow ws.
Definition frontFG n z (qe u0:nat) (sv:lin3e257_budget.fields) (mm:nat) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall q',winFG n z qe u0 sv mm q' -> 2*T<=q'<=16*T.
Theorem route_topG n z M fr qe u0 sv mm h w (R:list run) (mid:Q*tape) lo hi HI fs :
 let m:=S n in let k:=level n in let T:=dP (profile k (S z)) in
 guardsFG n z fr qe u0 sv mm h lo hi HI fs ->
 passedG n M fr qe u0 sv mm h (lin3f27_fold.rowsRuns (lin3i48_shape.rowsOf k z) (runsZ T w R)) mid ->
 exists dst q' b,mid -[tm]->* dst /\ winFG n z qe u0 sv mm q' /\
  lin3i44_tape.atGM M m (13+Z.of_nat z) T (lin3f27_link.F1,b) q' (runsZ T w R) dst.
Proof.
 intros m k T (Cm & Hh & Nf & G1 & Ok & Hi & Qw & Fl) At.
 unfold passedG in At. cbv zeta in At. fold m k in At,Cm,Hh,G1,Ok,Hi,Qw,Fl.
 set (ws:=lin3i48_shape.rowsOf k z) in *.
 assert (Len:length ws=3+z) by (apply lin3i48_shape.rows_len).
 destruct (lin3v11_tielevel.okL2_ok ws fs _ _ _ lo
   (hi+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) u0 mm) HI Ok ltac:(lia)) as (Rest & Fr).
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
 unfold winFG. cbv zeta. fold k ws. split;[exact B3|exact B2].
Qed.
Theorem face_nextG n z M fr qe u0 sv mm h (t:bool) u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v14_face.shapeF n z -> stopPassG n z M fr qe u0 sv mm h -> guardsFG n z fr qe u0 sv mm h lo hi HI fs -> frontFG n z qe u0 sv mm ->
 lin3v14_face.capF n (S z) M ->
 Wk n z t u -> c0 -[tm]->+ c -> siteAt n U c ->
 lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Bi Start Site Info.
 destruct (lin3i48_shape.info_shape k t u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_topG n z M fr qe u0 sv mm h w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (lin3v14_face.top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 destruct (lin3v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Ek N4 ltac:(lia)
   Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(lia)) (lin3v14_face.end_any n z q' t u r0 Ek Z1 Q Bi) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_next_iceG n z M fr qe u0 sv mm h u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v14_face.shapeF n z -> stopPassG n z M fr qe u0 sv mm h -> guardsFG n z fr qe u0 sv mm h lo hi HI fs -> frontFG n z qe u0 sv mm ->
 lin3v14_face.capF n (S z) M ->
 lin3e690_price.affordable k z true u -> c0 -[tm]->+ c -> siteAt n U c ->
 lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Af Start Site Info.
 destruct (lin3i48_level.info_shape_ice k u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_topG n z M fr qe u0 sv mm h w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (lin3v14_face.top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 assert (U1:1<=u).
 { unfold lin3e690_price.affordable,lin3e690_price.lowAt in Af. clear - Af. lia. }
 destruct (lin3i21_kind.ice_rear_any u r0 k z R U1 Ek St) as (p & Wp & Sf).
 destruct (lin3v11_rear.top_next_regularA (13+Z.of_nat z) M n z (S z) (Wk (S n) (S z)) w R q' b e Ek ltac:(lia)
   Full Q1 Q2 Uq Room (lin3v14_face.end_ice_any n z q' u p R Ek Z1 Q Af Wp Sf) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_stepG n0 z M fr qe u0 sv mm h (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3i48_level.entryW n z -> lin3v14_face.shapeF n z ->
 stopPassG n z M fr qe u0 sv mm h -> guardsFG n z fr qe u0 sv mm h lo hi HI fs -> frontFG n z qe u0 sv mm -> lin3v14_face.capF n (S z) M ->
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
   destruct (face_nextG n z M fr qe u0 sv mm h b v _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Bv
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3i14_f49_tail.entry_to_site_v n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (face_next_iceG n z M fr qe u0 sv mm h u _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Af
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
Qed.
Definition lastPass n (M:Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 forall U (c:Q*tape),siteAt n U c ->
  exists mid,c -[tm]->+ mid /\
   lin3i03_meter.metAt M m (lin3h97_link.frontS 9 (upperP k) fr (qe+wideMarker d r q)) (den (lin3e787_visit.lastRear k U)) mid.
Theorem pass_first n z M fr qe :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 lin3v14_cross.rootF n -> lastPass n M fr qe ->
 lin3v14_face.stopPass n z M fr qe (S q) (mk2 C).
Proof.
 intros k q C (First & Cq & Toll & Hx) LP. subst k q C.
 unfold lin3v14_face.stopPass. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v10_fold.rear_rows2 (level n) U _ _ First Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At).
 exists mid. split;[exact Run|].
 unfold lin3v14_face.passed. cbv zeta.
 replace (S (lastTurn (level n))-rootDate (level n)) with (S (lastTurn (level n)-rootDate (level n))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 exact At.
Qed.
Definition rootE n : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 lin3e670_initial.rootEmpty k C /\ S C<=q /\ lin3e786_switch.secondToll k=true /\
 lin3e653_start.horizonX k<=lin3e668_law.finalCall C.
Theorem pass_empty n z M fr qe :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 7<=k -> rootE n -> lastPass n M fr qe ->
 stopPassG n z M fr qe (S C) (lin3v15_empty.emptySlot k) (S q) (S (mk2 C)).
Proof.
 intros k q C K (Em & Cq & Toll & Hx) LP. subst k q C.
 unfold stopPassG. cbv zeta. intros U w R c Site EU.
 pose proof (lin3v15_empty.empty_rear (level n) U _ _ K Em Toll Hx EU) as Rear. cbv zeta in Rear.
 destruct (LP U c Site) as (mid & Run & At).
 exists mid. split;[exact Run|].
 unfold passedG. cbv zeta.
 replace (S (lastTurn (level n))-S (rootDate (level n))) with (S (lastTurn (level n)-S (rootDate (level n)))) by lia.
 unfold lin3i48_shape.rowsOf. rewrite <-Rear.
 match goal with |- context[lin3e716_iter.savedCount ?d ?r ?C ?h (S (?q-?C))] =>
   replace (lin3e716_iter.savedCount d r C h (S (q-C))) with (wideMarker d r q)
     by (unfold lin3e716_iter.savedCount;replace (C+(q-C)) with q by lia;reflexivity) end.
 exact At.
Qed.
