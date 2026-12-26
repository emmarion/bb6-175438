From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e573_order lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_x11_step lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3i22_rear lin3r_rules lin3v05_end lin3v20_mid lin3x07_short lin3x10_good lin3x11_sweep lin3x11_twentyone lin3x21_open.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit.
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
Local Notation lowQ n := (lin3e573_order.valueAt (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) (lin3h92_meter.lastTurnL (level n)) 0).
From L3 Require Import lin3x11_twentyone.
Theorem line_from_missing n0 z s m j lc lt qs hc P g ws (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=1073741824)%Z -> S k=4*s+5 -> Nat.even s=true -> 9<=S k<=S k ->
 lin3x21_open.anyWidth j -> lin3x21_open.anyCert (S k) j -> liftsAt (S k) ->
 S k<=16*m+43 -> 2*(8*S k+64)<=4*m+13 ->
 lin3ex6_mid.midOrbitR (S n) m j lc lt qs hc P g ws ->
 lin3x10_good.mergeRootW (S n) m -> (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true (S n) Q) -> lin3x07_short.twoShort (S n) ->
 (lowQ (S n)<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3x11_sweep.missRows (S n) m (S z) (lin3x07_short.qeShort (S n)) (lin3v20_mid.midRows lt qs ws) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> exitTwo n z dst0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k Ek Z1 Zc ES Ev K17 J Cert Lf HD Big Orb MR Room Two Zero LR Start Run (Out & Hand).
 assert (EL:level (S n)=4*s+5) by (rewrite <-ES;reflexivity).
 assert (K4:k mod 4=0).
 { assert (E:k=(s+1)*4) by (clear - ES;lia). rewrite E. apply Nat.Div0.mod_mul. }
 refine (lin3ex6u_c_x11_step.pair_step_lowS _ _ n0 z _ _ _ m j lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 J Cert Lf Orb _ Start Run Out).
 exact (lin3x11_sweep.missing_sweep (S n) m s (S z) _ EL Ev (proj1 K17) HD MR Room Two Zero Big LR).
Qed.
