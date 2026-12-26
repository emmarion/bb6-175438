(* lin3xs6_z_exe_ostep: lin3exe_ostep WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3exe_ostep. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e41_tow lin3e573_order lin3e584_row lin3e772_index lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3xs6_z_ex6u_c_w09_stepr lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v20_lfour lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w03_size lin3xs6_z_w03_size lin3w10_line lin3xs6_z_w10_line lin3x03_mid lin3x07_lend lin3xs6_z_x07_lend lin3x08_plug lin3xs6_z_x08_plug lin3x08_ready lin3xs6_z_x08_ready lin3x08_tick lin3x20_cross lin3xs6_z_x20_cross lin3x40_rootg lin3xs6_z_x40_rootg.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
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
From L3 Require Import lin3e223_place.
From L3 Require Import lin3exe_ostep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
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
Theorem occupied_part n z m all : let C:=4*m+14 in let QL:=lastTurnL (level n) in
 level n=z+7 -> 2*(8*level n+64)<=4*m+13 ->
 lin3x08_plug.occupiedAt n m -> lowContact n m ->
 (lin3e573_order.valueAt (d0 n) (r0 n) QL 0<=lin3e9_unit.AP (upperP (level n)))%Z ->
 lin3xs6_z_w10_line.sizesFour n z C -> rowsGrow all+rowGrow (d0 n) (r0 n) C (S QL)<=8*dP (lin3e584_row.profile (level n) (S z)) ->
 lin3x08_ready.rootReady n C /\ lin3xs6_z_x07_lend.frontV (lin3x03_mid.cutRow n m 2)=(F1,3) /\ lin3xs6_z_w10_line.rootGuardFour n z C (lin3x03_mid.cutRow n m 2).
Proof.
 intros C QL K1 Big Oc Lw Zero Sz Gr.
 assert (K7:7<=level n) by (clear - K1;lia).
 assert (Es:C=S (4*m+13)) by (unfold C;clear;lia).
 pose proof (lin3x08_plug.occupied_ready n m K7 Oc) as Rd. rewrite (lin3x08_plug.date_two m) in Rd.
 destruct (lin3xs6_z_w10_line.root_window n z C all K1 Sz Gr) as (Lo & Hi). fold QL in Hi. rewrite Es in *.
 split;[exact Rd|]. split;[exact (proj2 (lin3xs6_z_x40_rootg.line_slot n m K7 (proj1 Oc) Lw))|].
 exact (lin3xs6_z_x40_rootg.line_guard n m K7 Rd (proj1 Oc) Lw Zero Big F1 _ _ ltac:(discriminate) Lo Hi).
Qed.
Theorem line_from_four_occupied lowa lowb n0 z m wd hh rc cb lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=4*m+14 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+13 ->
 lin3x08_plug.occupiedAt (S n) m -> lowContact (S n) m -> (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true (S n) Q) -> lin3v20_lfour.fourBand (S n) ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3xs6_z_w10_line.sizesFour (S n) (S z) CR ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upperP (S k))) (F1,3) all fs -> List.last fs (F1,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S QL)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL CR Ek Z1 Zc K4 K17 Lf HD Big Oc Lw Room FL Zero Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (E:lin3x03_mid.cutDate m 2=CR) by (unfold lin3x03_mid.cutDate,CR;clear;lia).
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 assert (K41:level (S n) mod 4=1).
 { change (level (S n)) with (S k). pose proof (Nat.div_mod_eq k 4) as X. rewrite K4,Nat.add_0_r in X. rewrite X.
   replace (S (4*(k/4))) with (1+k/4*4) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. }
 destruct (occupied_part (S n) (S z) m all K1 Big Oc Lw Zero Sz Gr) as (Rd & Fr & Rg). fold CR in Rd,Rg.
 pose proof (lin3x08_plug.root_occupied (S n) m K7 HD Oc Room) as Rp. rewrite E in Rp.
 refine (lin3xs6_z_ex6u_c_w09_stepr.pair_step_lowRR lowa lowb n0 z hh rc cb m CR (lin3x03_mid.cutRow (S n) m 2) wd (S QL) F1 (lin3v20_lfour.qeFour (S n))
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb Rp _ _ Start Run Out).
 - exact (lin3xs6_z_x08_plug.stop_fourR (S n) CR _ K41 (proj1 K17) Rd FL).
 - exact (lin3xs6_z_x20_cross.line_rows_fourG (S n) (S z) CR _ all _ fs (F1,3) bb K1 Sz Gr Sh Len Fr Free Last Rg).
Qed.
