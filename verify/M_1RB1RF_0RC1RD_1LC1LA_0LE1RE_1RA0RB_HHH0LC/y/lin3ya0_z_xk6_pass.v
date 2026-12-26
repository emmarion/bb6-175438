(* lin3ya0_z_xk6_pass: lin3xk6_pass, NO LEVEL CAP.  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3xk6_root lin3xk6_step lin3xs6_z_xk6_step lin3ya0_z_xk6_step lin3xk6_win lin3xs6_z_xk6_win lin3xk6_link lin3xs6_z_xk6_link lin3x11_rowm lin3xs6_z_x11_rowm lin3e714_train lin3xs6_z_e714_train lin3e41_fin lin3h22_values.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e395_band lin3e41_tow lin3e573_order lin3e584_row lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3ya0_z_ex6u_c_w09_stepr lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w03_size lin3xs6_z_w03_size lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_mid lin3x03_tape lin3xs6_z_x03_tape lin3x07_cross lin3xs6_z_x07_cross lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x08_plug lin3xs6_z_x08_plug lin3x08_ready lin3xs6_z_x08_ready lin3x31_line lin3xs6_z_x31_line lin3x32_line lin3xs6_z_x32_line lin3x32_one lin3xs6_z_x32_one.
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
From L3 Require Import lin3x32_line lin3xs6_z_x32_line.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xk6_pass.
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
Local Notation gfront := lin3i42_link.gfront.
Local Notation qeTwo := lin3x03_ltwo.qeTwo.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation twoTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n))))).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Theorem line_from_passN lowa lowb n0 z m t0 wd hh rc cb lc lt qs hc P g x w ws all fs bb fr0 qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let C:=lin3x03_mid.cutDate m t0 in
 let d:=lin3e41_fin.d3K (S k) wd wd 0 in let r:=@lin3h22_values.amountAt true (S k) 0 in let dm:=(d,r,S x,S m,w) in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+11 -> t0<=3 ->
 lin3x07_site.rootDatesV (S n) C -> (forall Q,Q<C -> lin3h05_origin.roomAtO true (S n) Q) ->
 lin3xs6_z_x07_site.passF (S n) (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) fr0 qe -> qeShort (S n)<=qe<=qeShort (S n)+8 ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3xs6_z_x31_line.sizesFull (S n) (S z) C ->
 wd=80 -> lin3xk6_root.midOrbitN (S n) m wd lc lt qs hc P g x ws -> (forall wz,lin3xk6_root.midRowsN lt qs ws wz -> wz=all) -> length (dm::all)=3+S z ->
 dP d=Pnx (upperP (S k)) -> 129<=dP d -> lin3xk6_link.leanShape d r x -> S x<S m -> x/2<=S x/2 ->
 (forall f0 lo hi,Pnx (dP d)+39<=lo -> hi+rowGrow d r (S x) (S m)+4<=lin3e714_train.limit (dP d) -> lin3xs6_z_x11_rowm.rowGuardM 10 d r (S x) (x/2) (S m) (f0,3) lo hi) ->
 lin3xs6_z_w03_size.rowsAll2 11 (Pnx (Pnx (upperP (S k)))) (lin3f27_link.FV,3) all fs -> List.last fs (lin3f27_link.FV,3)=(F1,bb) ->
 rowsGrow (dm::all)+rowGrow (d0 (S n)) (r0 (S n)) C (S QL)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL C d r dm Ek Z1 Zc K4 K17 Lf HD Big T0 RD Room Pa Near Zero Sz Ew Orb Sh Len Ed B129 Ls Um Hh Gm Free Last Gr Start Run Out Hand.
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 pose proof (lin3x08_ready.ready_ordinary (S n) _ K7 RD) as Rd. pose proof RD as (Lim & _ & _ & Late). fold QL in Late.
 pose proof (lin3xs6_z_x07_site.stop_passV (S n) C (lin3x03_mid.cutRow (S n) m t0) _ fr0 qe K7 RD Pa) as St.
 assert (Nf:lin3x03_tape.settle fr0<>FV) by (destruct fr0;discriminate).
 destruct (lin3xs6_z_x31_line.root_window (S n) (S z) C _ (dm::all) K1 Sz Gr Near) as (Lo & Hi).
 destruct (ordinary_guard (S n) m t0 QL _ _ _ T0 K7 Rd Lim (Nat.lt_le_incl _ _ Late) Zero Big Nf Lo Hi) as (Sl & Gd).
 assert (Aw:lin3x21_open.anyWidth wd) by (rewrite Ew;exact I). assert (Ac:lin3x21_open.anyCert (S k) wd) by (rewrite Ew;exact I).
 refine (lin3ya0_z_xk6_step.pair_step_lowN lowa lowb n0 z hh rc cb m C (lin3x03_mid.cutRow (S n) m t0) wd (S QL) _ _ dm x
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 Aw Ac Lf Orb (lin3x08_plug.root_ready (S n) m t0 T0 K7 HD Lim Room Rd) _ _ Start Run Out).
 - exact St.
 - exact (lin3xs6_z_xk6_win.line_rows_lean (S n) (S z) C _ _ d r x (S m) w all K1 Sz Gr Near _ _ fs (slotFront t0) bb Nf Sh Len Sl Ed B129 Ls Um Hh (Gm _) Free Last Gd).
Qed.
