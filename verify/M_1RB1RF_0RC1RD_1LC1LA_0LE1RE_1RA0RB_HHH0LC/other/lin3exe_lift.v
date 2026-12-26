From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e41_tow lin3e573_order lin3e584_row lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3x03_mid lin3x07_four lin3x07_site lin3x08_plug lin3x08_ready lin3x14_line lin3x32_line.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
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
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Open Scope nat_scope.
Theorem line_from_lift_any lowa lowb n0 z s m t0 wd hh rc cb lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=lin3x03_mid.cutDate m t0 in let f0:=lin3x32_line.slotFront t0 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=1073741824)%Z -> S k=4*s+5 -> Nat.even s=false -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+11 -> t0<=3 ->
 lin3x07_site.rootDatesV (S n) CR -> (forall Q,Q<CR -> lin3h05_origin.roomAtO true (S n) Q) -> lin3x07_four.fourLift (S n) ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) (S QL) 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3x14_line.sizesLift (S n) (S z) CR ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP (S k))) (f0,3) all fs -> List.last fs (f0,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S (S QL))<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL CR f0 Ek Z1 Zc ES Od K17 Lf HD Big T0 RD Room FL Zero Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (EL:level (S n)=4*s+5) by (rewrite <-ES;reflexivity).
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 assert (K4:k mod 4=0).
 { assert (E:k=(s+1)*4) by (clear - ES;lia). rewrite E. apply Nat.Div0.mod_mul. }
 pose proof (lin3x08_ready.ready_ordinary (S n) _ K7 RD) as Rd. pose proof RD as (Lim & _ & _ & Late). fold QL in Late.
 destruct (lin3x14_line.root_window (S n) (S z) CR all K1 Sz Gr) as (Lo & Hi). fold QL in Hi.
 destruct (lin3x32_line.ordinary_guard (S n) m t0 (S QL) FE _ _ T0 K7 Rd Lim (Nat.lt_le_incl _ _ (Nat.lt_lt_succ_r _ _ Late)) Zero Big ltac:(discriminate) Lo Hi) as (Sl & Gd).
 refine (lin3ex6u_c_w09_stepr.pair_step_lowRR lowa lowb n0 z hh rc cb m CR (lin3x03_mid.cutRow (S n) m t0) wd (S (S QL)) FE (lin3x07_four.qeLift (S n))
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb (lin3x08_plug.root_ready (S n) m t0 T0 K7 HD Lim Room Rd) _ _ Start Run Out).
 - exact (lin3x07_four.line_stop_liftV_FE (S n) CR _ s EL Od (proj1 K17) RD FL).
 - exact (lin3x14_line.line_rows_lift (S n) (S z) CR _ all K1 Sz Gr _ fs (f0,3) bb Sh Len Sl Free Last Gd).
Qed.
Theorem lift_date0 lowa lowb n0 z s m wd hh rc cb lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=4*m+12 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=1073741824)%Z -> S k=4*s+5 -> Nat.even s=false -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+11 ->
 lin3x07_site.rootDatesV (S n) CR -> (forall Q,Q<CR -> lin3h05_origin.roomAtO true (S n) Q) -> lin3x07_four.fourLift (S n) ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) (S QL) 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3x14_line.sizesLift (S n) (S z) CR ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP (S k))) (FE,3) all fs -> List.last fs (FE,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S (S QL))<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL CR. assert (E:lin3x03_mid.cutDate m 0=CR) by (unfold lin3x03_mid.cutDate,CR;clear;lia).
 pose proof (line_from_lift_any lowa lowb n0 z s m 0 wd hh rc cb lc lt qs hc P g ws all fs bb src dst0) as H.
 cbv zeta in H. rewrite E in H. intros A1 A2 A3 A4 A5 A6 A7 A8 A9. exact (H A1 A2 A3 A4 A5 A6 A7 A8 A9 (Nat.le_0_l 3)).
Qed.
Theorem lift_date2 lowa lowb n0 z s m wd hh rc cb lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=4*m+14 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=1073741824)%Z -> S k=4*s+5 -> Nat.even s=false -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+11 ->
 lin3x07_site.rootDatesV (S n) CR -> (forall Q,Q<CR -> lin3h05_origin.roomAtO true (S n) Q) -> lin3x07_four.fourLift (S n) ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) (S QL) 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3x14_line.sizesLift (S n) (S z) CR ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3w03_size.rowsAll2 10 (Pnx (upperP (S k))) (F1,3) all fs -> List.last fs (F1,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S (S QL))<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL CR. assert (E:lin3x03_mid.cutDate m 2=CR) by (unfold lin3x03_mid.cutDate,CR;clear;lia).
 pose proof (line_from_lift_any lowa lowb n0 z s m 2 wd hh rc cb lc lt qs hc P g ws all fs bb src dst0) as H.
 cbv zeta in H. rewrite E in H. intros A1 A2 A3 A4 A5 A6 A7 A8 A9. exact (H A1 A2 A3 A4 A5 A6 A7 A8 A9 ltac:(clear;lia)).
Qed.
