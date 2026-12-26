(* lin3xg4_step (written by work/lin3xg4/gen_sweep.py) *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e41_tow lin3e573_order lin3e584_row lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_x11_step lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3x07_short lin3x07_site lin3x10_good lin3x10_leanroot lin3x29_line lin3x29_sweep lin3x31_line.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation priceC n m := (lin3e573_order.valueAt (d0 n) (r0 n) (4*m+12) (lin3e259_index.markerAt 2 (4*m+12))).
Local Open Scope nat_scope.
From L3 Require lin3xf2_root lin3xf2_sweep.
From L3 Require lin3xg4_sweep.
(* THE LEVEL STEP: a line level whose root is missing, merge class, at the odd date 4m+13; the level is a variable, no cap; any stop on the pass route *)
Theorem line_from_merge lowa lowb n0 z m wd hh rc cb fr0 qe lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=1073741824)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+13 ->
 lin3x10_good.mergeRootW (S n) m ->
 (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true (S n) Q) ->
 lin3x07_site.passF (S n) (wid (S n)) fr0 qe -> lin3x07_short.qeShort (S n)<=qe<=lin3x07_short.qeShort (S n)+8 ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3x31_line.sizesFull (S n) (S z) (4*m+14) ->
 lin3xf2_root.midOrbitM (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP (S k))) (F1,3) all fs -> List.last fs (F1,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) (4*m+14) (S QL)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL Ek Z1 Zc K4 K17 Lf HD Big MR Room Pa Qe Zero Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 refine (lin3xf2_sweep.pair_step_lowS lowa lowb n0 z hh rc cb m wd lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb _ Start Run Out).
 exact (lin3xg4_sweep.merge_sweep (S n) m (S z) fr0 qe _ K7 HD MR Room Pa Zero Big
   (lin3xg4_sweep.miss_rows_any (S n) m (S z) qe all _ fs bb K1 Sz Gr Qe Sh Len Free Last)).
Qed.
