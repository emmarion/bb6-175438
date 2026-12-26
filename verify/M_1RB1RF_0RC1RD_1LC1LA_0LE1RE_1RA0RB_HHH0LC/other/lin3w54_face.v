From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e41_tow lin3e504_hist lin3e584_row lin3e671_law lin3e690_price lin3e720_land lin3e756_wide lin3e769_width lin3e785_join lin3e787_site lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v11_rear lin3v11_tielevel lin3v13_link lin3v14_face lin3w54_third.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e787_site.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation passed := lin3v14_face.passed.
Local Notation rootRowF := lin3v14_face.rootRowF.
Local Notation capF := lin3v14_face.capF.
Definition rowsE k z : list lin3f27_fold.rowD :=
 lin3i48_shape.secondRow k::lin3f34_rows.paidRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z.
Lemma rowsE_len k z : Datatypes.length (rowsE k z)=3+z.
Proof. unfold rowsE. cbn [Datatypes.length]. rewrite lin3i48_shape.above_len. reflexivity. Qed.
Definition stopPassE n z (M:Z) (fr:lin3f27_link.front) (qe mm h:nat) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall U w (R:list run) (c:Q*tape),siteAt n U c ->
  U=lin3f27_fold.rowsRuns (lin3f34_rows.paidRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R) ->
  exists mid,c -[tm]->+ mid /\
   passed n M fr qe mm h (lin3f27_fold.rowsRuns (rowsE k z) (runsZ T w R)) mid.
Definition guardsE n z (fr:lin3f27_link.front) (qe mm h lo hi HI:nat) (fs:list gfront) : Prop :=
 let k:=level n in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let v:=lin3e720_land.slots k C in
 let f1:=lin3i42_link.botG (lin3f27_link.FE,3) v in
 C<mm /\ h<=C/2+1 /\ fr<>lin3f27_link.FV /\
 lin3v13_link.rowGuardV 9%Z d r C h mm v (fr,3) (lo+2*(3+z)+1) hi /\
 lin3v11_tielevel.okL2 10%Z (Pnx (upperP k)) f1 lo HI (rowsE k z) fs /\
 hi+lin3f27_link.rowGrow d r C mm+lin3f27_fold.rowsGrow (rowsE k z)<=HI /\
 lo+2*(3+z)+1<=qe<=hi /\
 fst (List.last fs f1)=lin3f27_link.F1.
Definition winE n z (qe mm q':nat) : Prop :=
 let k:=level n in let ws:=rootRowF k mm::rowsE k z in
 qe+lin3i42_low.rowsLowG ws<=q'+2*(3+z)+1 /\ q'<=qe+lin3f27_fold.rowsGrow ws.
Definition frontE n z (qe mm:nat) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall q',winE n z qe mm q' -> 2*T<=q'<=16*T.
Definition shapeE n z : Prop :=
 let k:=level n in
 lin3w54_third.thirdSpent k /\ lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) /\
 forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i).
Theorem route_topE n z M fr qe mm h w (R:list run) (mid:Q*tape) lo hi HI fs :
 let m:=S n in let k:=level n in let T:=dP (profile k (S z)) in
 guardsE n z fr qe mm h lo hi HI fs ->
 passed n M fr qe mm h (lin3f27_fold.rowsRuns (rowsE k z) (runsZ T w R)) mid ->
 exists dst q' b,mid -[tm]->* dst /\ winE n z qe mm q' /\
  lin3i44_tape.atGM M m (13+Z.of_nat z) T (lin3f27_link.F1,b) q' (runsZ T w R) dst.
Proof.
 intros m k T (Cm & Hh & Nf & G1 & Ok & Hi & Qw & Fl) At.
 unfold passed,lin3v14_face.passed in At. cbv zeta in At. fold m k in At,Cm,Hh,G1,Ok,Hi,Qw,Fl.
 set (ws:=rowsE k z) in *.
 assert (Len:length ws=3+z) by (apply rowsE_len).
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
 unfold winE,rootRowF,lin3v14_face.rootRowF. cbv zeta. fold k ws. split;[exact B3|exact B2].
Qed.
Theorem face_nextE n z M fr qe mm h (t:bool) u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 shapeE n z -> stopPassE n z M fr qe mm h -> guardsE n z fr qe mm h lo hi HI fs -> frontE n z qe mm ->
 capF n (S z) M ->
 Wk n z t u -> c0 -[tm]->+ c -> siteAt n U c ->
 lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & F4 & Ab) Pass Gd Fr Cap Bi Start Site Info.
 destruct (lin3w54_third.info_shapeE k t u r0 z R U Ek X F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_topE n z M fr qe mm h w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (lin3v14_face.top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 destruct (lin3v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Ek N4 ltac:(lia)
   Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(lia)) (lin3v14_face.end_any n z q' t u r0 Ek Z1 Q Bi) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_next_iceE n z M fr qe mm h u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 shapeE n z -> stopPassE n z M fr qe mm h -> guardsE n z fr qe mm h lo hi HI fs -> frontE n z qe mm ->
 capF n (S z) M ->
 lin3e690_price.affordable k z true u -> c0 -[tm]->+ c -> siteAt n U c ->
 lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & F4 & Ab) Pass Gd Fr Cap Af Start Site Info.
 destruct (lin3w54_third.info_shape_iceE k u r0 z R U Ek X F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_topE n z M fr qe mm h w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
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
Theorem face_stepE n0 z M fr qe mm h (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3i48_level.entryW n z -> shapeE n z ->
 stopPassE n z M fr qe mm h -> guardsE n z fr qe mm h lo hi HI fs -> frontE n z qe mm -> capF n (S z) M ->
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
   destruct (face_nextE n z M fr qe mm h b v _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Bv
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3i14_f49_tail.entry_to_site_v n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (face_next_iceE n z M fr qe mm h u _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Af
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
Qed.
