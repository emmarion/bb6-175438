From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e671_law lin3e690_price lin3e700_space lin3e756_wide lin3e769_width lin3e785_join lin3e786_fields lin3e786_test lin3e787_site lin3e787_stop lin3f49_tail lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3r_rules lin3v05_end lin3v14_face lin3v18_facew lin3w43_one lin3w43_root lin3x05_face lin3x05_one lin3x05_site.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e671_law lin3e786_fields.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e700_space lin3e787_site lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e787_site lin3e700_space.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation occSite := lin3x05_site.occSite.
Local Notation guardsFW := lin3v18_facew.guardsFW.
Local Notation frontFW := lin3v18_facew.frontFW.
Definition enterOcc n : Prop :=
 forall U c,lin3e786_fields.atRoot n U c -> exists dst,c -[tm]->+ dst /\ occSite n U dst.
Theorem enter_from_date n : let k:=level n in 7<=k -> rootDate k mod 2=1 ->
 (forall U c,lin3e786_fields.atRoot n U c -> exists dst,c -[tm]->+ dst /\ lin3x05_one.occAt n U dst) -> enterOcc n.
Proof.
 intros k K Odd En U c H.
 destruct (En U c H) as (c1 & R1 & A1).
 destruct (lin3x05_site.occ_shift n U c1 K Odd A1) as (mid & R2 & At).
 pose proof (lin3e700_space.room_to_cross n K) as Room.
 pose proof (lin3e787_stop.stop_exact k _ K eq_refl) as Which.
 destruct (lin3e787_site.select_pair _ _ _ _ _ Room Which At) as (dst & P & End).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 (progress_evstep_trans _ _ _ _ R2 P))|].
 split;[|exact (conj Which End)].
 intro Toll. destruct (proj2 (proj2 H) Toll) as (R & w & _ & Base & _). exact Base.
Qed.
Theorem enter_high n : let k:=level n in 7<=k -> rootDate k mod 4=1 -> lin3w43_root.highPrice k (rootDate k) -> enterOcc n.
Proof.
 intros k K M P. apply (enter_from_date n K (proj1 P)). intros U c. exact (lin3w43_one.high_one n U c K M P).
Qed.
Theorem entry_to_site n t u g r z h src :
 let k:=level n in
 lin3e756_wide.Wide n t u g r z h src -> lin3e785_join.entryPrices k z h -> lin3e786_test.secondOK k=true -> enterOcc n ->
 exists c R U edge,src -[tm]->+ c /\
  lin3e785_join.entryInfo k t u z h (lin3f49_tail.savedV t u r k z) R U /\ c -[tm]->+ edge /\ occSite n U edge /\ src -[tm]->+ edge.
Proof.
 intros k W Prices OK Choice.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 (proj1 W));lia).
 destruct (lin3f49_tail.entry_return_v _ _ _ _ _ _ _ _ W Prices) as
    (c & R & U & site & mid & P & Ten & Visit & Pin & Tail & Data & Move & Start).
 destruct (lin3e786_fields.to_root n U mid K (proj1 (lin3e786_test.second_decides k K) OK) Start) as (root & Path & At).
 destruct (Choice U root At) as (edge & Go & Site).
 exists c,R,U,edge. split;[exact P|]. split;[exact Data|].
 split;[exact (progress_trans _ _ _ _ (evstep_progress_trans _ _ _ _ Move Path) Go)|]. split;[exact Site|].
 exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Path) Go).
Qed.
Theorem entry_to_site_ice n t u g r z h src :
 let k:=level n in
 lin3i14_e756_wide.Wide n t u g r z h src -> lin3i14_e785_join.entryPrices k z h -> lin3e786_test.secondOK k=true -> enterOcc n ->
 exists c R U edge,src -[tm]->+ c /\
  lin3i14_e785_join.entryInfo k t u z h (lin3i14_f49_tail.savedV t u r k z) R U /\ c -[tm]->+ edge /\ occSite n U edge /\ src -[tm]->+ edge.
Proof.
 intros k W Prices OK Choice.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 (proj1 W));lia).
 destruct (lin3i14_f49_tail.entry_return_v _ _ _ _ _ _ _ _ W Prices) as
    (c & R & U & site & mid & P & Ten & Visit & Pin & Tail & Data & Move & Start).
 destruct (lin3e786_fields.to_root n U mid K (proj1 (lin3e786_test.second_decides k K) OK) Start) as (root & Path & At).
 destruct (Choice U root At) as (edge & Go & Site).
 exists c,R,U,edge. split;[exact P|]. split;[exact Data|].
 split;[exact (progress_trans _ _ _ _ (evstep_progress_trans _ _ _ _ Move Path) Go)|]. split;[exact Site|].
 exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ P Move) Path) Go).
Qed.
Definition entryA n z : Prop :=
 let k:=level n in lin3e785_join.entryPrices k z Inner /\ lin3e786_test.secondOK k=true /\ enterOcc n.
Theorem face_step_any n0 z M fr qe u0 sv mm h w2 (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 entryA n z -> lin3v14_face.shapeF n z ->
 lin3x05_face.stopPassO n z M fr qe u0 sv mm h w2 -> guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs -> frontFW n z qe u0 sv mm w2 -> lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k Ek N4 Z1 Zc (EP & S2 & RC) Sh Pass Gd Fr Cap Start Nx.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (entry_to_site n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   destruct (lin3x05_face.face_nextO n z M fr qe u0 sv mm h w2 b v _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Bv
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (entry_to_site_ice n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (lin3x05_face.face_next_iceO n z M fr qe u0 sv mm h w2 u _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Af
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
Qed.
