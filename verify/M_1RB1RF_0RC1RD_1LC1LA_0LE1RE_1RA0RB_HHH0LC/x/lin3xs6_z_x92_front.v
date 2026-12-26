(* lin3xs6_z_x92_front: lin3x92_front WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x92_front. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e37_lean lin3e395_band lin3e504_hist lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_solid lin3e675_zero lin3e699_guard lin3e700_space lin3e705_end lin3e705_gate lin3e707_token lin3e707_train lin3e710_exact lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_rear lin3e716_turn lin3e787_site lin3e787_visit lin3e91_chain lin3e93_sweep lin3e96_ind lin3f01_trail lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i16_three lin3xs6_z_i16_three lin3i39_rows lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3i47_metfront lin3xs6_z_i47_metfront lin3r_rules lin3v16_foldg lin3xs6_z_v16_foldg lin3w41_band lin3w41_series lin3w41_site lin3x07_fcap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e93_sweep.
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
From L3 Require Import lin3e700_space lin3e93_sweep.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest lin3e787_visit lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_site lin3e96_ind lin3e91_chain lin3f01_trail lin3e93_sweep.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e787_site lin3e700_space lin3f01_trail lin3e710_exact lin3e705_gate lin3e716_turn lin3e716_rear lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3x92_front.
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
Local Notation frontS := lin3xs6_z_h97_link.frontS.
Local Transparent upperP.
Definition frontC mg P (fr:lin3f27_link.front) q c s := lin3xs6_z_e714_reserve.margin mg (p4 P) (lin3f27_link.fK fr) (lin3h97_link.sH fr) q c s.
Theorem lift_front_fold0 n q T src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (tailPairs q) in
 let b:=Nat.even u in let g:=externalGap k q in
 Nat.even m=true -> leftCount m=1 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3x07_fcap.mergeLift k (20+8*(q+2)) (3+2*(q+2)) -> 4<=u -> (L6K k<=g)%N ->
 tailAt n (Lres m (Fb1R m)) (tailPairs q) (tailBase k q) (tailWait q) g (trailRuns [] T) src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (fun s=>exists c,frontC 9 (upperP k) (lin3i39_rows.entryFront b) (PK k+4+u*(PK k+3)+tailWait q) c s) (den T) dst.
Proof.
 intros m k u b g Ev One Room Room2 Lift U4 Pay Start.
 assert (K:3<=k) by (unfold k,level;lia).
 destruct (lin3w41_series.lift_series n q g Room Room2 Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
 destruct (lin3xs6_z_v16_foldg.fold_entered n _ _ _ g _ src Ev One Ser Sm Xa N U4 Pay (lin3w41_band.liftcap k q K Lift) Start)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & _ & _ & En).
 fold m k u b in Sz,Qc,En.
 exists mid. split;[exact Run|].
 unfold lin3xs6_z_i44_pass.enteredM in En. cbn [trailRuns] in En.
 refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ En).
 intros s E. exists c. replace (PK k+4+u*(PK k+3)+tailWait q) with qe by lia.
 unfold frontC. change (S m+2) with k in E. unfold lin3xs6_z_i39_walk.entryR in E.
 destruct b;exact E.
Qed.
Theorem site_front_fold_lift0 n U c :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 let u:=turnsLeft m (tailPairs q) in
 k mod 4=3 -> 7<=k -> lin3w41_band.liftFour k q -> 2*(18+4*q)+12<=cntA m false ->
 siteAt n U c ->
 intact d r (S q) h -> permit d r (S q) -> h<=S q -> fitsRow d r (S q) h ->
 forced d r (S q) -> digitOK d r (S q) ->
 4<=u -> wideMarker d r (S q)=0 ->
 exists dst,c -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3e395_band.initial_width m (Fb1R m)) m
   (fun s=>exists cr,frontC 9 (upperP k) (lin3i39_rows.entryFront (Nat.even u)) (PK k+4+u*(PK k+3)+tailWait q) cr s)
   (den (putRear d r (S q) h (lastRear k U))) dst.
Proof.
 intros m k q d r h u K4 K H Count Site In Test M Fit Force Digit U4 J0.
 destruct (lin3i16_three.three_left n K4) as (Ev & One). fold m in Ev,One.
 destruct (lin3w41_site.lift_site n U c K H Count Site In Test M Fit Force Digit) as (mid & Run & Pay & At).
 fold m k q d r h in Pay,At.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 pose proof (lin3w41_band.chooses_lift k q K H) as Lift.
 destruct (lin3e715_saved.saved_gaps k (S q) K) as (Len & _). fold d r in Len. rewrite J0 in Len.
 assert (Em:previousGaps k (S q)=[]) by (destruct (previousGaps k (S q));[reflexivity|cbn in Len;lia]).
 rewrite Em in At.
 destruct (lift_front_fold0 n q _ mid Ev One Room Count Lift U4 Pay At) as (dst & Go & End).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) End).
Qed.
