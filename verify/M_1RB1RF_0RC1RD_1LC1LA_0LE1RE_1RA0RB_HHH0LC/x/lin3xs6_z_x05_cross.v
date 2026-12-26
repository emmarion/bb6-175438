(* lin3xs6_z_x05_cross: lin3x05_cross WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x05_cross. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e720_land lin3e786_switch lin3e787_stop lin3f01_guard lin3f01_site lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v14_cross lin3xs6_z_v14_cross lin3v14_face lin3xs6_z_v14_face lin3v14_size lin3xs6_z_v14_size lin3x05_face lin3xs6_z_x05_face lin3x05_guard lin3xs6_z_x05_guard lin3x05_last lin3xs6_z_x05_last lin3x05_pass lin3xs6_z_x05_pass lin3x05_site.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law.
From L3 Require Import lin3e699_guard lin3e700_space.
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
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space.
From L3 Require Import lin3e223_cycle lin3e699_guard lin3e671_law.
From L3 Require Import lin3e221_blocks lin3e786_switch lin3e787_stop.
From L3 Require Import lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e700_space.
From L3 Require Import lin3x05_cross.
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
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Wk := lin3v05_end.Wk.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation capF := lin3v14_face.capF.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation occCase := lin3x05_site.occCase.
Local Notation slots := lin3e720_land.slots.
Definition occRows n z qe lo hi HI fs : Prop :=
 let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 Pnx (dP d)+39<=lo+2*(3+z)+1 /\ hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) /\
 lin3xs6_z_x05_last.rowsO n z (lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)) qe lo hi HI (lin3f27_link.rowGrow d r C (S q)) fs.
Theorem occ_any_step n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3xs6_z_x05_pass.lastPassO n M fr qe -> fr<>lin3f27_link.FV -> occRoot k ->
 lin3x05_face.entryO n z -> shapeF n z -> occRows n z qe lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q Ek Z1 Zc LP Nf (Case & X4 & Big & Lq & Toll) Ew Sh (Lo & Hi & Rw) V1 V2 QL QH Cap Start Nx.
 pose proof (lin3xs6_z_x05_last.occ_guards n z fr qe lo hi HI fs ltac:(fold k;lia) Case X4 Big Lq Nf Lo Hi Rw) as Gd.
 exact (lin3xs6_z_x05_last.occ_step n0 z M fr qe v src lo hi HI fs Ek Z1 Zc LP Toll Ew Sh Gd V1 V2 QL QH Cap Start Nx).
Qed.
Theorem occ_cross_fold n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let jj:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_site.tailGuard n q CrossTwo ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d -> ~enables k (j+2) (S d) -> 4<=u ->
 lin3v14_cross.qeCrossF n+jj+2<=lin3e714_train.limit (upperP k) ->
 occRoot k -> lin3x05_face.entryO n z -> shapeF n z -> occRows n z (lin3v14_cross.qeCrossF n) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n m k q d j u jj Ek K4 Z1 Zc Stop Tg Room Count Ar Gt En Nen U4 Lim Rt Ew Sh Rw Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 destruct (lin3v14_size.turns_near n) as [T1 T2]. cbv zeta in T1,T2.
 pose proof Rt as (_ & _ & _ & Lq & _). fold q in Lq.
 refine (occ_any_step n0 z _ _ _ (turnsLeft (S n) (S (18+4*lastTurn (level n)))) src lo hi HI fs Ek Z1 Zc
   (lin3xs6_z_x05_last.occ_crossTwo_fold n K4 ltac:(fold k;lia) Stop Tg Room Count Ar Gt En Nen U4 Lim (fun _=>Lq))
   ltac:(discriminate) Rt Ew Sh Rw _ _ _ _ Cap Start Nx);
  try (fold n;lia); unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra; cbv zeta; fold n; subst k q; lia.
Qed.
