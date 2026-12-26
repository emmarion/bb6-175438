From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e257_budget lin3e41_tow lin3e584_row lin3e690_price lin3e756_wide lin3e769_width lin3e785_join lin3e786_fields lin3e786_test lin3f27_fold lin3f27_link lin3f49_tail lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v11_rear lin3v14_face lin3v15_faceg lin3v18_facew lin3x05_site.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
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
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e786_fields.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occCase := lin3x05_site.occCase.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation guardsFW := lin3v18_facew.guardsFW.
Local Notation frontFW := lin3v18_facew.frontFW.
Local Notation route_topW := lin3v18_facew.route_topW.
Theorem entry_to_occ n t u g r z h src :
 let k:=level n in
 lin3e756_wide.Wide n t u g r z h src -> lin3e785_join.entryPrices k z h -> lin3e786_test.secondOK k=true -> occCase k ->
 exists c R U edge,src -[tm]->+ c /\
  lin3e785_join.entryInfo k t u z h (lin3f49_tail.savedV t u r k z) R U /\ c -[tm]->+ edge /\ occSite n U edge /\ src -[tm]->+ edge.
Proof.
 intros k W Prices OK Choice.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 (proj1 W));lia).
 destruct (lin3f49_tail.entry_return_v _ _ _ _ _ _ _ _ W Prices) as
    (c & R & U & site & mid & P & Ten & Visit & Pin & Tail & Data & Move & Start).
 destruct (lin3e786_fields.to_root n U mid K (proj1 (lin3e786_test.second_decides k K) OK) Start) as (root & Path & At).
 destruct (lin3x05_site.occ_site n U root K Choice At) as (edge & Go & Site).
 exists c,R,U,edge. split;[exact P|]. split;[exact Data|].
 split;[exact (progress_trans _ _ _ _ (evstep_progress_trans _ _ _ _ Move Path) Go)|]. split;[exact Site|].
 exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Path) Go).
Qed.
Theorem entry_to_occ_ice n t u g r z h src :
 let k:=level n in
 lin3i14_e756_wide.Wide n t u g r z h src -> lin3i14_e785_join.entryPrices k z h -> lin3e786_test.secondOK k=true -> occCase k ->
 exists c R U edge,src -[tm]->+ c /\
  lin3i14_e785_join.entryInfo k t u z h (lin3i14_f49_tail.savedV t u r k z) R U /\ c -[tm]->+ edge /\ occSite n U edge /\ src -[tm]->+ edge.
Proof.
 intros k W Prices OK Choice.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 (proj1 W));lia).
 destruct (lin3i14_f49_tail.entry_return_v _ _ _ _ _ _ _ _ W Prices) as
    (c & R & U & site & mid & P & Ten & Visit & Pin & Tail & Data & Move & Start).
 destruct (lin3e786_fields.to_root n U mid K (proj1 (lin3e786_test.second_decides k K) OK) Start) as (root & Path & At).
 destruct (lin3x05_site.occ_site n U root K Choice At) as (edge & Go & Site).
 exists c,R,U,edge. split;[exact P|]. split;[exact Data|].
 split;[exact (progress_trans _ _ _ _ (evstep_progress_trans _ _ _ _ Move Path) Go)|]. split;[exact Site|].
 exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Path) Go).
Qed.
Definition entryO n z : Prop :=
 let k:=level n in lin3e785_join.entryPrices k z Inner /\ lin3e786_test.secondOK k=true /\ occCase k.
Definition stopPassO n z (M:Z) (fr:lin3f27_link.front) (qe u0:nat) (sv:lin3e257_budget.fields) (mm h:nat)
  (w2:lin3f27_fold.rowD) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall U w (R:list run) (c:Q*tape),occSite n U c ->
  U=lin3f27_fold.rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ T w R) ->
  exists mid,c -[tm]->+ mid /\
   lin3v15_faceg.passedG n M fr qe u0 sv mm h (lin3f27_fold.rowsRuns (rowsW k z w2) (runsZ T w R)) mid.
Theorem face_nextO n z M fr qe u0 sv mm h w2 (t:bool) u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v14_face.shapeF n z -> stopPassO n z M fr qe u0 sv mm h w2 -> guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs -> frontFW n z qe u0 sv mm w2 ->
 lin3v14_face.capF n (S z) M ->
 Wk n z t u -> c0 -[tm]->+ c -> occSite n U c ->
 lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Bi Start Site Info.
 destruct (lin3i48_shape.info_shape k t u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_topW n z M fr qe u0 sv mm h w2 w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (lin3v14_face.top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 destruct (lin3v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Ek N4 ltac:(lia)
   Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(lia)) (lin3v14_face.end_any n z q' t u r0 Ek Z1 Q Bi) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_next_iceO n z M fr qe u0 sv mm h w2 u r0 U (R:list run) (c:Q*tape) lo hi HI fs :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v14_face.shapeF n z -> stopPassO n z M fr qe u0 sv mm h w2 -> guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs -> frontFW n z qe u0 sv mm w2 ->
 lin3v14_face.capF n (S z) M ->
 lin3e690_price.affordable k z true u -> c0 -[tm]->+ c -> occSite n U c ->
 lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Af Start Site Info.
 destruct (lin3i48_level.info_shape_ice k u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (route_topW n z M fr qe u0 sv mm h w2 w R mid lo hi HI fs Gd Pa) as (e & q' & b & Go & Wq & At).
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
Theorem face_stepO n0 z M fr qe u0 sv mm h w2 (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 entryO n z -> lin3v14_face.shapeF n z ->
 stopPassO n z M fr qe u0 sv mm h w2 -> guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs -> frontFW n z qe u0 sv mm w2 -> lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k Ek N4 Z1 Zc (EP & S2 & RC) Sh Pass Gd Fr Cap Start Nx.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (entry_to_occ n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   destruct (face_nextO n z M fr qe u0 sv mm h w2 b v _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Bv
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (entry_to_occ_ice n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (face_next_iceO n z M fr qe u0 sv mm h w2 u _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Af
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
Qed.
