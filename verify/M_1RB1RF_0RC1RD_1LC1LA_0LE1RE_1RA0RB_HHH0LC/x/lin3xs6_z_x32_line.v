(* lin3xs6_z_x32_line: lin3x32_line WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x32_line. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e257_measured lin3e259_index lin3e41_tow lin3e573_order lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e9_unit lin3f27_link lin3xs6_z_f27_link lin3h15_e504_hist lin3h17_e546_gate lin3v13_link lin3xs6_z_v13_link lin3x03_mid lin3x07_lend lin3xs6_z_x07_lend lin3x08_ready lin3xs6_z_x08_ready lin3x14_rootg lin3xs6_z_x14_rootg lin3x15_rootz lin3xs6_z_x15_rootz lin3x17_rootq lin3xs6_z_x17_rootq lin3x32_rootp lin3xs6_z_x32_rootp.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e257_measured lin3e259_index.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3x32_line.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter lin3e716_seed.rootSeed.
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
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Theorem ordinary_guard n m t0 L (fr:lin3f27_link.front) lo hi : t0<=3 -> let C:=lin3x03_mid.cutDate m t0 in
 7<=level n -> lin3x08_ready.rootReady n C -> (forall Q,Q<C -> @lin3h17_e546_gate.rootLimit true (level n) Q) -> C<=L ->
 (lin3e573_order.valueAt (d0 n) (r0 n) L 0<=lin3e9_unit.AP (dP (d0 n)))%Z -> 2*(8*level n+64)<=4*m+11 ->
 fr<>FV -> Pnx (dP (d0 n))+39<=lo -> hi+rowGrow (d0 n) (r0 n) C (S L)+3<=lin3e714_train.limit (dP (d0 n)) ->
 lin3xs6_z_x07_lend.frontV (lin3x03_mid.cutRow n m t0)=(slotFront t0,3) /\
 lin3xs6_z_v13_link.rowGuardV 9 (d0 n) (r0 n) C (lin3e259_index.markerAt 2 C) (S L) (lin3x03_mid.cutRow n m t0) (fr,3) lo hi /\
 0<lin3e716_iter.savedCount (d0 n) (r0 n) C (lin3e259_index.markerAt 2 C) (S L-C).
Proof.
 intros T C K Rd Lim Late Zero Big Nf Lo Hi.
 assert (EC:C=S (4*m+11+t0)) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Lm:forall Q,Q<=4*m+11+t0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) by (intros Q H;apply Lim;rewrite EC;exact (proj2 (Nat.lt_succ_r _ _) H)).
 clearbody C. subst C. clear Lim.
 destruct t0 as [|[|[|[|t0]]]];[| | | |exfalso;clear - T;lia].
 - replace (4*m+11+0) with (4*m+11) in * by (clear;lia).
   split;[exact (proj2 (lin3xs6_z_x15_rootz.root_slot n m K Lm))|exact (lin3xs6_z_x15_rootz.root_guard n m L K Rd Lm Late Zero Big fr lo hi Nf Lo Hi)].
 - replace (4*m+11+1) with (4*m+12) in * by (clear;lia).
   split;[exact (proj2 (lin3xs6_z_x32_rootp.root_slot n m K Lm))|exact (lin3xs6_z_x32_rootp.root_guard n m L K Rd Lm Late Zero ltac:(clear - Big;lia) fr lo hi Nf Lo Hi)].
 - replace (4*m+11+2) with (4*m+13) in * by (clear;lia).
   split;[exact (proj2 (lin3xs6_z_x14_rootg.root_slot n m K Lm))|exact (lin3xs6_z_x14_rootg.root_guard n m L K Rd Lm Late Zero ltac:(clear - Big;lia) fr lo hi Nf Lo Hi)].
 - replace (4*m+11+3) with (4*m+14) in * by (clear;lia).
   split;[exact (proj2 (lin3xs6_z_x17_rootq.root_slot n m K Lm))|exact (lin3xs6_z_x17_rootq.root_guard n m L K Rd Lm Late Zero ltac:(clear - Big;lia) fr lo hi Nf Lo Hi)].
Qed.
