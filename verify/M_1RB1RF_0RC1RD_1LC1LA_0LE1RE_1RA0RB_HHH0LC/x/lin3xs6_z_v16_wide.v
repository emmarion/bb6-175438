(* lin3xs6_z_v16_wide: lin3v16_wide WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v16_wide. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e37_lean lin3e395_band lin3e504_hist lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_solid lin3e675_zero lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e707_token lin3e707_train lin3e710_exact lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_rear lin3e716_turn lin3e787_site lin3e787_visit lin3e91_chain lin3e96_ind lin3f01_trail lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i16_three lin3xs6_z_i16_three lin3i39_rows lin3i45_ascent lin3i45_band lin3i45_site lin3i47_cap lin3i47_metfront lin3xs6_z_i47_metfront lin3i47_series lin3r_rules lin3v16_foldg lin3xs6_z_v16_foldg.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero.
Import ListNotations.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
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
From L3 Require Import lin3e700_space.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest lin3e787_visit.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_site lin3e96_ind lin3e91_chain lin3f01_trail.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e787_site lin3e700_space lin3f01_trail lin3e710_exact lin3e705_gate lin3e716_turn lin3e716_rear lin3e712_rest lin3i45_band lin3i45_ascent.
From L3 Require Import lin3i45_site.
From L3 Require Import lin3v16_wide.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex tailAt headFits.
Local Open Scope nat_scope.
Local Opaque tailAt.
Local Transparent upperP.
Theorem wide_front_fold n q gs T src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (tailPairs q) in
 let b:=Nat.even u in let g:=externalGap k q in
 Nat.even m=true -> leftCount m=1 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 wideLift k (20+8*(q+2)) (3+2*(q+2)) -> 4<=u -> (L6K k<=g)%N ->
 Forall (lin3e715_saved.taggedGap (upperP k)) gs -> gs<>[] -> length gs<=lin3e707_train.ceiling k ->
 tailAt n (Lres m (Fb1R m)) (tailPairs q) (tailBase k q) (tailWait q) g (trailRuns gs T) src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m (lin3xs6_z_h97_link.frontS 9 (upperP k) (lin3i39_rows.entryFront b)
   (PK k+4+u*(PK k+3)+tailWait q+length gs)) (den T) dst.
Proof.
 intros m k u b g Ev One Room Room2 Lift U4 Pay Tg Ne Len Start.
 assert (K:3<=k) by (unfold k,level;lia).
 destruct (lin3i47_series.wide_series n q g Room Room2 Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
 destruct (lin3xs6_z_v16_foldg.fold_entered n _ _ _ g _ src Ev One Ser Sm Xa N U4 Pay (lin3i47_cap.wide_cap k q K Lift) Start)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & _ & _ & En).
 fold m k u b in Sz,Qc,En.
 pose proof (proj1 (lin3e707_token.large_scale k K)) as Big.
 assert (P0:128<=upperP (S m+2)).
 { change (S m+2) with k. unfold upperP,Pnx,PK. lia. }
 assert (Lim:2*lin3e707_train.ceiling k<=lin3e714_train.limit (upperP (S m+2))).
 { change (S m+2) with k. unfold lin3e707_train.ceiling,lin3e714_train.limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. lia. }
 change (upperP k) with (upperP (S m+2)) in Tg.
 destruct (lin3xs6_z_i47_metfront.met_entered_any _ m b qe c gs T mid P0 Tg Q64 ltac:(lia) (or_intror Ne) En) as (dst & Go & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run Go)|].
 replace (PK k+4+u*(PK k+3)+tailWait q+length gs) with (qe+length gs) by lia. exact At.
Qed.
Theorem site_front_fold n U c :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 let u:=turnsLeft m (tailPairs q) in let j:=wideMarker d r (S q) in
 k mod 4=3 -> 7<=k -> wideFour k q -> 2*(18+4*q)+12<=cntA m false ->
 siteAt n U c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 4<=u -> 0<j -> j<=lin3e707_train.ceiling k ->
 exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) (lin3i39_rows.entryFront (Nat.even u))
     (PK k+4+u*(PK k+3)+tailWait q+j)) (den (putRear d r (S q) h (lastRear k U))) dst.
Proof.
 intros m k q d r h u j K4 K H Count Site In Test M Fit Force Digit U4 J0 Jc.
 destruct (lin3i16_three.three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (wide_site n U c K H Count Site In Test M Fit Force Digit) as (mid & Run & Pay & At).
 fold m k q d r h in Pay,At.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 pose proof (chooses_wide k q K H) as Lift.
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & Tg). fold d r j in Len.
 assert (Ne:previousGaps k (S q)<>[]).
 { intro C. rewrite C in Len. cbn in Len. lia. }
 destruct (wide_front_fold n q _ _ mid Ev One Room Count Lift U4 Pay Tg Ne
   ltac:(rewrite Len;exact Jc) At) as (dst & Go & End).
 fold m k u in End. rewrite Len in End.
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) End).
Qed.
