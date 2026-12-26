(* lin3ya3_z_xs8_stop: lin3xs8_stop over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e227_upper lin3e669_align lin3e678_scale lin3e696_room lin3e716_iter lin3e716_seed lin3e786_switch lin3e787_shift lin3f01_enter.
From L3 Require lin3e504_hist lin3e573_order lin3e671_law lin3e705_gate lin3e710_exact lin3e715_saved lin3e787_pair lin3e787_site lin3e83_law lin3e9_unit lin3ex4_pass lin3f01_site lin3f27_link lin3i08_join lin3v08_fold lin3w01_gen lin3x92_cap lin3xe9_pass lin3xf1_pass lin3xs4_stop lin3ya3_z_xs4_stop lin3y03_num.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3xd9_band lin3xd9_tail lin3xd9_site lin3xd9_read lin3xs6_z_xd9_read lin3e787_visit lin3e368_origin lin3e787_site lin3e705_gate.
From L3 Require Import lin3xs8_full lin3xs8_band lin3xs8_tail lin3xs8_lpass lin3ya3_z_xs8_lpass lin3xs8_gpass lin3ya3_z_xs8_gpass lin3xs4_more lin3ya3_z_xs4_more lin3e41_tow lin3e570_row lin3e594_prefix lin3e663_drift lin3e664_solid lin3e664_prefix lin3e672_lean lin3e675_zero lin3e716_rear lin3e716_turn lin3e525_plan lin3e669_origin lin3e695_base lin3e787_pair lin3e37_lean lin3e137_cnt lin3e96_ind lin3f01_trail lin3e710_exact lin3e705_gate lin3xs8_band lin3xs8_tail.
From L3 Require Import lin3xs8_stop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Notation siteR := lin3xs4_stop.siteR.
Local Notation onePass := lin3ya3_z_xs4_stop.onePass.
Local Notation twoPass := lin3ya3_z_xs4_stop.twoPass.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation tailSite := lin3f01_site.tailSite.
Local Notation selected := lin3e787_site.selected.
Local Notation uT := lin3v08_fold.uT.
Local Notation stopP := lin3y03_num.stopP.
Local Notation ThreeLean := lin3y03_num.ThreeLean.
Section Full.
Local Open Scope nat_scope.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.
Theorem full_siteR n rear c :
 let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 7<=k -> fullFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 siteR n rear c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 exists dst,c -[tm]->+ dst /\ (L6K k<=externalGap k q)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q)
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) h rear)) dst.
Proof.
 intros k q d r h K H Count (_ & Sel) In Test M Fit Force Digit.
 fold k q in Sel. rewrite (full_stop k q H) in Sel.
 change (pairSite n q rear MergeFour c) in Sel.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 fold d r in V,Rap. fold d in L.
  assert (Old:kept d r (S q) h rear [(passGaps d r (S q) h,None,None)] rear).
 { split;[exact In|]. reflexivity. }
 destruct (turn_kept d r (S q) h rear _ rear V Rap L Test Old M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 change (walks (dP d) (rowIn d r (S q)) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 assert (E0:den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) pre Y).
 { unfold denZ. change (upperP k) with (dP d). rewrite <-Eq. reflexivity. }
 destruct (site_full_tail n q rear c pre post Y T1 Room (chooses_full k q K H) Count Sel E0 Act)
   as (dst & Run & Pay & End).
 exists dst. split;[exact Run|]. split;[exact Pay|].
 assert (Out':runsZ (upperP (level n)) post T1=
   trailRuns (previousGaps (level n) (S (lastTurn (level n)))) (putRear d r (S q) h rear)) by exact Out.
 cbv zeta in End. rewrite Out' in End. exact End.
Qed.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Hypothesis W : lin3xs8_band.fullFour k q.
Hypothesis Cq : C<q.
Theorem ok_full : 0<wideMarker d r (S q) -> StopOK n z (S (S q)).
Proof.
 intro J0. assert (K:7<=k) by (clear - Kz;lia). pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 destruct (lin3xe9_pass.last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 exists (lin3xe9_pass.capOf n),(lin3xf1_pass.frLift n),(lin3xe9_pass.qeLift n),(18+4*q+4). split;[|exact (lin3xf1_pass.size_lift n0 z Kz Z1 Rt)].
 right. split;[reflexivity|]. split;[exact J0|]. unfold lin3ya3_z_xs4_stop.twoPass. cbv zeta. intros rear c Site.
 destruct (full_siteR n rear c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At).
 destruct (lin3ya3_z_xs8_lpass.read_full n0 z Kz Z1 Rt W J0 _ m1 Pay At) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
Theorem ok_full_gone : 2*(8*k+64)<=C -> (lin3e9_unit.AP (upperP k)<lin3e573_order.valueAt d r (S q) 0)%Z -> StopOK n z (S q).
Proof.
 intros Big Ap. assert (K:7<=k) by (clear - Kz;lia). pose proof (lin3w01_gen.trail_count n z Kz) as Cnt.
 assert (J0:wideMarker d r (S q)=0) by (apply lin3x92_cap.marker_gone;rewrite (lin3i08_join.root_scale k);exact Ap).
 destruct (lin3xe9_pass.last_rows k K Cq) as (In & Te & M & Fit & Fo & Di).
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & _). cbv zeta in Len. rewrite J0 in Len.
 assert (Em:previousGaps k (S q)=[]) by (destruct (previousGaps k (S q));[reflexivity|cbn in Len;clear - Len;lia]).
 refine (ok_one n z (lin3xe9_pass.capOf n) lin3f27_link.FE (lin3xe9_pass.qeZero n) (18+4*q) _ (lin3xe9_pass.size_zero n0 z Kz Z1 Rt)).
 unfold lin3ya3_z_xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (full_siteR n rear c K W Cnt Site In Te M Fit Fo Di) as (m1 & R1 & Pay & At). rewrite Em in At.
 destruct (lin3ya3_z_xs8_gpass.read_full_gone n0 z Kz Z1 P64 Rt W Ap Cq Big _ _ m1 Pay J0 At eq_refl) as (mid & R2 & End). exists mid. split;[exact (progress_trans _ _ _ _ R1 R2)|exact End].
Qed.
End Full.
