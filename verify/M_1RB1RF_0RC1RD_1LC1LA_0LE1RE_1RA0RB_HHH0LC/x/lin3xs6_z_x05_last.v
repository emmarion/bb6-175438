(* lin3xs6_z_x05_last: lin3x05_last WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x05_last. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e720_land lin3e786_switch lin3e787_stop lin3e91_chain lin3f01_guard lin3f01_site lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i08_join lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3i16_three lin3xs6_z_i16_three lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3v08_fold lin3xs6_z_v08_fold lin3v11_tielevel lin3xs6_z_v11_tielevel lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v18_facew lin3xs6_z_v18_facew lin3x05_face lin3xs6_z_x05_face lin3x05_guard lin3xs6_z_x05_guard lin3x05_pass lin3xs6_z_x05_pass lin3x05_site.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space.
From L3 Require Import lin3e223_cycle lin3e91_chain lin3e699_guard lin3e671_law.
From L3 Require Import lin3e221_blocks lin3e786_switch lin3e787_stop.
From L3 Require Import lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e700_space.
From L3 Require Import lin3x05_last.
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
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation capF := lin3v14_face.capF.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occCase := lin3x05_site.occCase.
Local Notation occRear := lin3x05_site.occRear.
Local Notation lastPassO := lin3xs6_z_x05_pass.lastPassO.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation slots := lin3e720_land.slots.
Local Notation rowsW := lin3v18_facew.rowsW.
Theorem occ_crossTwo_pinch n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 lin3i08_join.trailOK n ->
 lastPassO n (lin3i08_pass.startMeter m (Fb1R m)) lin3f27_link.FE (lin3v14_cross.qeCrossP n).
Proof.
 intros m k q K4 K Stop Tg Tr.
 unfold lin3i08_join.trailOK in Tr. cbv zeta in Tr. destruct Tr as (Room & Count & Ar & Gt & En & U4 & Pos & Jc).
 subst m. subst k. subst q.
 unfold lin3xs6_z_x05_pass.lastPassO. cbv zeta. intros U c Site.
 pose proof (site_tailO n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3xs6_z_i08_root.met_site_reading n (lastTurn (level n)) _ c1 K4 Room Count Stop Ar Gt En U4 Tgs ltac:(rewrite Len;exact Jc)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz.
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_cross.qeCrossP. cbv zeta.
 rewrite <-Len.
 match goal with |- context[lin3xs6_z_h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.
Theorem occ_crossTwo_fold n :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let jj:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=3 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d -> ~enables k (j+2) (S d) -> 4<=u ->
 lin3v14_cross.qeCrossF n+jj+2<=lin3e714_train.limit (upperP k) -> (Nat.even u=false -> 0<jj) ->
 lastPassO n (lin3e395_band.initial_width m (Fb1R m)) lin3f27_link.FE (lin3v14_cross.qeCrossF n).
Proof.
 intros m k q d j u jj K4 K Stop Tg Room Count Ar Gt En Nen U4 Lim Pos.
 unfold lin3v14_cross.qeCrossF in Lim. cbv zeta in Lim.
 subst m jj u d j. subst k. subst q.
 unfold lin3xs6_z_x05_pass.lastPassO. cbv zeta. intros U c Site.
 pose proof (site_tailO n U c K) as ST. cbv zeta in ST. rewrite Stop in ST.
 destruct (ST Tg Site) as (c1 & R0 & Ts). clear ST.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K) as (Len & Tgs). cbv zeta in Len.
 destruct (lin3xs6_z_i16_three.three_site_reading n (lastTurn (level n)) _ c1 K4 Room Count Ar Gt En Nen U4 Tgs
   ltac:(rewrite Len;lia)
   ltac:(intros E Hn;rewrite Hn in Len;cbn [length] in Len;specialize (Pos E);lia) Ts) as (mid & qq & Run & Sz & At).
 cbv zeta in Sz.
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|].
 unfold lin3v14_cross.qeCrossF. cbv zeta.
 rewrite <-Len.
 match goal with |- context[lin3xs6_z_h97_link.frontS _ _ _ ?a] => replace a with qq by lia end.
 exact At.
Qed.
Definition rowsO n z (f1:gfront) (qe lo hi HI grow:nat) (fs:list gfront) : Prop :=
 let k:=level n in
 lin3xs6_z_v11_tielevel.okL2 10%Z (Pnx (upperP k)) f1 lo HI (rowsW k z (secondOcc k)) fs /\
 hi+grow+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))<=HI /\
 lo+2*(3+z)+1<=qe<=hi /\
 fst (List.last fs f1)=lin3f27_link.F1.
Theorem occ_guards n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=S (rootDate k) in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> occCase k -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=rootDate k ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 rowsO n z (lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)) qe lo hi HI (lin3f27_link.rowGrow d r C (S q)) fs ->
 lin3xs6_z_v18_facew.guardsFW n z fr qe C (slots k C) (S q) (mk2 C) (secondOcc k) lo hi HI fs.
Proof.
 intros k C q d r K Case X4 Big Lq Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (lin3xs6_z_x05_guard.occ_guard k fr _ hi K Case X4 Big Lq Nf Lo Hi) as (Cq & Hh & G & _).
 unfold lin3xs6_z_v18_facew.guardsFW. cbv zeta. fold k C q d r.
 split;[lia|]. split;[exact Hh|]. split;[exact Nf|].
 split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Theorem occ_step n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lastPassO n M fr qe -> lin3e786_switch.secondToll k=true ->
 lin3x05_face.entryO n z -> shapeF n z ->
 lin3xs6_z_v18_facew.guardsFW n z fr qe C (slots k C) (S q) (mk2 C) (secondOcc k) lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C Ek Z1 Zc LP Toll Ew Sh Gd V1 V2 QL QH Cap Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cq:C<=q) by (pose proof (proj1 Gd) as H;fold k q C in H;lia).
 exact (lin3xs6_z_x05_face.face_stepO n0 z M fr qe C (slots k C) (S q) (mk2 C) (secondOcc k) src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (lin3xs6_z_x05_pass.pass_occ n z M fr qe ltac:(fold k;lia) Cq Toll LP) Gd
   (lin3xs6_z_x05_pass.front_bandO n z fr qe C _ _ lo hi HI fs v Ek ltac:(fold k C;lia) Gd V1 V2 QL QH) Cap Start Nx).
Qed.
