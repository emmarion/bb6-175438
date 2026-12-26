From BusyCoq Require Individual62 TM.
From L3 Require lin3xi2_site lin3xi2_rear.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e37_lean lin3e41_tow lin3e504_hist lin3e525_plan lin3e570_row lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_solid lin3e669_origin lin3e672_lean lin3e675_zero lin3e695_base lin3e699_guard lin3e700_space lin3e705_gate lin3e710_exact lin3e712_rest lin3e716_rear lin3e716_turn lin3e787_pair lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3e96_ind lin3f01_trail lin3i45_ascent lin3i45_band lin3i45_tail lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e570_row lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e672_lean lin3e675_zero.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e525_plan lin3e669_origin.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e695_base.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e223_place lin3e672_lean lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_place lin3e700_space lin3e787_site lin3e96_ind lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex tailAt headFits.
From L3 Require Import lin3e672_lean lin3e570_row lin3e504_hist lin3e137_cnt lin3e91_chain lin3e669_origin lin3e695_base lin3e525_plan lin3e787_site lin3e787_pair lin3e700_space lin3f01_trail lin3e710_exact lin3e705_gate lin3e716_turn lin3e716_rear lin3e712_rest lin3i45_band lin3i45_ascent lin3i45_tail.
Local Open Scope nat_scope.
Local Opaque tailAt.
From L3 Require Import lin3xi2_rear.
Local Opaque lastRearB.
(* lin3xq3_site (gen_bottom.py): lin3i45_site.wide_site over siteB *)
Theorem wide_siteB n U c :
 let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 7<=k -> wideFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 lin3xi2_site.siteB n U c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 exists dst,c -[tm]->+ dst /\ (L6K k<=externalGap k q)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q)
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) h (lastRearB k U))) dst.
Proof.
 intros k q d r h K H Count (_ & _ & Sel) In Test M Fit Force Digit.
 fold k q in Sel. rewrite (wide_stop k q H) in Sel.
 change (pairSite n q (lastRearB k U) MergeFour c) in Sel.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 fold d r in V,Rap. fold d in L.
 set (rear:=lastRearB k U) in *.
 assert (Old:kept d r (S q) h rear [(passGaps d r (S q) h,None,None)] rear).
 { split;[exact In|]. reflexivity. }
 destruct (turn_kept d r (S q) h rear _ rear V Rap L Test Old M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 change (walks (dP d) (rowIn d r (S q)) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 assert (E0:den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) pre Y).
 { unfold denZ. change (upperP k) with (dP d). rewrite <-Eq. reflexivity. }
 destruct (site_wide_tail n q rear c pre post Y T1 Room (chooses_wide k q K H) Count Sel E0 Act)
   as (dst & Run & Pay & End).
 exists dst. split;[exact Run|]. split;[exact Pay|].
 assert (Out':runsZ (upperP (level n)) post T1=
   trailRuns (previousGaps (level n) (S (lastTurn (level n)))) (putRear d r (S q) h rear)) by exact Out.
 cbv zeta in End. rewrite Out' in End. exact End.
Qed.
