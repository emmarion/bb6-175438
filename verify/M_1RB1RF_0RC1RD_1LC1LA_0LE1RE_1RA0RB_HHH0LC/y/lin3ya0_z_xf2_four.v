(* lin3ya0_z_xf2_four: lin3xf2_four, NO LEVEL CAP.  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e41_tow lin3e573_order lin3e584_row lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3ya0_z_ex6u_c_w09_stepr lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v20_lfour lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w03_size lin3xs6_z_w03_size lin3w10_line lin3xs6_z_w10_line lin3x03_mid lin3x07_cross lin3xs6_z_x07_cross lin3x07_lend lin3xs6_z_x07_lend lin3x07_site lin3xs6_z_x07_site lin3x08_plug lin3xs6_z_x08_plug lin3x08_ready lin3xs6_z_x08_ready lin3x14_rootg lin3xs6_z_x14_rootg lin3x15_rootz lin3xs6_z_x15_rootz lin3x20_cross lin3xs6_z_x20_cross.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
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
From L3 Require lin3xf2_root lin3xf2_step lin3ya0_z_xf2_step lin3xf2_sweep lin3ya0_z_xf2_sweep.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xf2_four.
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
Theorem line_from_four lowa lowb n0 z m t0 wd hh rc cb lc lt qs hc P g ws all fs f0 bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=lin3x03_mid.cutDate m t0 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> t0<=3 ->
 lin3x07_site.rootDatesV (S n) CR -> (forall Q,Q<CR -> lin3h05_origin.roomAtO true (S n) Q) -> lin3v20_lfour.fourBand (S n) ->
 lin3xs6_z_w10_line.sizesFour (S n) (S z) CR ->
 lin3xf2_root.midOrbitM (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3xs6_z_x07_lend.frontV (lin3x03_mid.cutRow (S n) m t0)=f0 -> lin3xs6_z_w10_line.rootGuardFour (S n) (S z) CR (lin3x03_mid.cutRow (S n) m t0) ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upperP (S k))) f0 all fs -> List.last fs f0=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S QL)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL CR Ek Z1 Zc K4 K17 Lf HD T0 RD Room FL Sz Orb Sh Len Fr Rg Free Last Gr Start Run Out Hand.
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 assert (K41:level (S n) mod 4=1).
 { change (level (S n)) with (S k). pose proof (Nat.div_mod_eq k 4) as E. rewrite K4,Nat.add_0_r in E. rewrite E.
   replace (S (4*(k/4))) with (1+k/4*4) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. }
 pose proof (lin3x08_ready.ready_ordinary (S n) _ K7 RD) as Rd. pose proof RD as (Lim & _).
 refine (lin3ya0_z_xf2_step.pair_step_lowRR lowa lowb n0 z hh rc cb m CR (lin3x03_mid.cutRow (S n) m t0) wd (S QL) F1 (lin3v20_lfour.qeFour (S n))
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb (lin3x08_plug.root_ready (S n) m t0 T0 K7 HD Lim Room Rd) _ _ Start Run Out).
 - exact (lin3xs6_z_x07_cross.line_stop_fourV (S n) CR _ K41 (proj1 K17) RD FL).
 - exact (lin3xs6_z_x20_cross.line_rows_fourG (S n) (S z) CR _ all _ fs f0 bb K1 Sz Gr Sh Len Fr Free Last Rg).
Qed.
