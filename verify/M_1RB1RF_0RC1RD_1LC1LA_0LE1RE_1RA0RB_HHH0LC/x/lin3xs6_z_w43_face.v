(* lin3xs6_z_w43_face: lin3w43_face WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w43_face. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e671_law lin3e690_price lin3e700_space lin3e756_wide lin3e769_width lin3e785_join lin3e786_fields lin3e786_test lin3e787_site lin3e787_stop lin3f49_tail lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3r_rules lin3v05_end lin3v14_face lin3xs6_z_v14_face lin3v18_facew lin3xs6_z_v18_facew lin3w43_one lin3w43_root lin3x05_face lin3xs6_z_x05_face lin3x05_one lin3x05_site.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e671_law.
From L3 Require Import lin3e700_space.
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
From L3 Require Import lin3e671_law lin3e786_fields.
From L3 Require Import lin3e787_stop.
From L3 Require Import lin3e700_space lin3e787_site lin3e787_stop.
From L3 Require Import lin3e787_site lin3e700_space.
From L3 Require Import lin3w43_face.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation occSite := lin3x05_site.occSite.
Local Notation guardsFW := lin3xs6_z_v18_facew.guardsFW.
Local Notation frontFW := lin3v18_facew.frontFW.
Theorem face_step_any n0 z M fr qe u0 sv mm h w2 (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 entryA n z -> lin3v14_face.shapeF n z ->
 lin3xs6_z_x05_face.stopPassO n z M fr qe u0 sv mm h w2 -> guardsFW n z fr qe u0 sv mm h w2 lo hi HI fs -> frontFW n z qe u0 sv mm w2 -> lin3v14_face.capF n (S z) M ->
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
   destruct (lin3xs6_z_x05_face.face_nextO n z M fr qe u0 sv mm h w2 b v _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Bv
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (entry_to_site_ice n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (lin3xs6_z_x05_face.face_next_iceO n z M fr qe u0 sv mm h w2 u _ U R edge lo hi HI fs Ek N4 Z1 Zc Sh Pass Gd Fr Cap Af
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
Qed.
