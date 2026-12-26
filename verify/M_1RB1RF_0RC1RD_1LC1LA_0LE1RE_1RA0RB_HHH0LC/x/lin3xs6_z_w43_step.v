(* lin3xs6_z_w43_step: lin3w43_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w43_step. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e720_land lin3e786_switch lin3e9_unit lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3v08_exit lin3xs6_z_v08_exit lin3v08_fold lin3xs6_z_v08_fold lin3v08_size lin3v14_face lin3xs6_z_v14_face lin3v18_facew lin3xs6_z_v18_facew lin3w43_face lin3xs6_z_w43_face lin3w43_guard lin3xs6_z_w43_guard lin3x05_cross lin3xs6_z_x05_cross lin3x05_guard lin3xs6_z_x05_guard lin3x05_last lin3xs6_z_x05_last lin3x05_merge lin3xs6_z_x05_merge lin3x05_pass lin3xs6_z_x05_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
From L3 Require Import lin3e699_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e223_place lin3e35_kap.
From L3 Require Import lin3e504_hist.
From L3 Require Import lin3w43_step.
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
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation capF := lin3v14_face.capF.
Local Notation lastPassO := lin3xs6_z_x05_pass.lastPassO.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation slots := lin3e720_land.slots.
Local Notation bandT := lin3v08_fold.bandT.
Local Notation uT := lin3v08_fold.uT.
Local Notation qeT := lin3v08_fold.qeT.
Local Open Scope nat_scope.
Theorem guards_any n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=S (rootDate k) in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP d))%Z -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> 2*(8*k+64)<=rootDate k ->
 0<wideMarker d r q -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r C (S q)+3<=lin3e714_train.limit (dP d) ->
 lin3xs6_z_x05_last.rowsO n z (lin3i42_link.botG (lin3f27_link.FE,3) (slots k C)) qe lo hi HI (lin3f27_link.rowGrow d r C (S q)) fs ->
 lin3xs6_z_v18_facew.guardsFW n z fr qe C (slots k C) (S q) (mk2 C) (secondOcc k) lo hi HI fs.
Proof.
 intros k C q d r K Odd XA X4 Big Lq Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (lin3xs6_z_w43_guard.guard_any k fr _ hi K Odd XA X4 Big Lq Nf Lo Hi) as (Cq & Hh & G & _).
 unfold lin3xs6_z_v18_facew.guardsFW. cbv zeta. fold k C q d r.
 split;[lia|]. split;[exact Hh|]. split;[exact Nf|].
 split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Theorem step_from_guards n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lastPassO n M fr qe -> lin3e786_switch.secondToll k=true ->
 lin3w43_face.entryA n z -> shapeF n z ->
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
 exact (lin3xs6_z_w43_face.face_step_any n0 z M fr qe C (slots k C) (S q) (mk2 C) (secondOcc k) src lo hi HI fs Ek N4 Z1 Zc Ew Sh
   (lin3xs6_z_x05_pass.pass_occ n z M fr qe ltac:(fold k;lia) Cq Toll LP) Gd
   (lin3xs6_z_x05_pass.front_bandO n z fr qe C _ _ lo hi HI fs v Ek ltac:(fold k C;lia) Gd V1 V2 QL QH) Cap Start Nx).
Qed.
Theorem occ_step_any n0 z M fr qe v (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3xs6_z_x05_pass.lastPassO n M fr qe -> fr<>lin3f27_link.FV -> occRootA k ->
 lin3w43_face.entryA n z -> shapeF n z -> lin3xs6_z_x05_cross.occRows n z qe lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q Ek Z1 Zc LP Nf (Odd & XA & X4 & Big & Lq & Toll) Ew Sh (Lo & Hi & Rw) V1 V2 QL QH Cap Start Nx.
 pose proof (guards_any n z fr qe lo hi HI fs ltac:(fold k;lia) Odd XA X4 Big Lq Nf Lo Hi Rw) as Gd.
 exact (step_from_guards n0 z M fr qe v src lo hi HI fs Ek Z1 Zc LP Toll Ew Sh Gd V1 V2 QL QH Cap Start Nx).
Qed.
Theorem merge_fold_any n0 z (full:bool) (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 bandT k q full -> qeT n full+j+1<=lin3e714_train.limit (upperP k) ->
 occRootA k -> lin3w43_face.entryA n z -> lin3v14_face.shapeF n z ->
 lin3xs6_z_x05_cross.occRows n z (qeT n full) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q j Ek K4 Z1 Zc B Lim Rt Ew Sh Rw Start Nx.
 assert (N4:4<=n) by (unfold k,level in Ek;lia).
 assert (Cap:lin3v08_fold.capT n (S z)).
 { apply lin3v08_size.cap_step_two;[lia|].
   apply Nat.even_spec. unfold k,n,level in K4. exists (2*((S (S (S n0))+2)/4)).
   pose proof (Nat.div_mod (S (S (S n0))+2) 4 ltac:(lia)) as D1. clear - K4 D1. lia. }
 pose proof Rt as (_ & _ & _ & _ & Lq & _). fold q in Lq.
 assert (Q:uT n*(PK k+3)+2*q+7<=qeT n full /\ qeT n full<=uT n*(PK k+3)+2*q+16*(PK k+3)+40).
 { unfold lin3v08_fold.qeT,lin3v08_exit.shortSize. cbv zeta. fold k q.
   destruct full;destruct (Nat.even (uT n));split;lia. }
 refine (occ_step_any n0 z _ _ _ (uT n) src lo hi HI fs Ek Z1 Zc
   (lin3xs6_z_x05_merge.occ_mergeTwo_fold n full K4 ltac:(fold k;lia) B Lim Lq)
   _ Rt Ew Sh Rw _ _ (proj1 Q) (proj2 Q) Cap Start Nx); [|fold n;lia|fold n;lia].
 unfold lin3v08_fold.frT. match goal with |- (if ?b then _ else _)<>_ => destruct b end;discriminate.
Qed.
