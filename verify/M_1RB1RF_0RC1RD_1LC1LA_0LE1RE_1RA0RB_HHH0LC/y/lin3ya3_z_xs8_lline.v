(* lin3ya3_z_xs8_lline: lin3xs8_lline over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya3/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e594_prefix lin3e669_align lin3e671_law lin3e678_scale lin3e696_room lin3e699_guard lin3e712_rest lin3e716_seed lin3e786_switch lin3e787_pair lin3e787_shift lin3e787_visit lin3f01_enter lin3f01_trail.
From L3 Require lin3e227_upper lin3e257_measured lin3e573_order lin3e584_row lin3e659_bound lin3e707_token lin3e714_train lin3e717_paid lin3e9_unit lin3ex6_mid lin3ex6_open lin3ya0_z_ex6u_c_w09_stepr lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h70_root lin3h92_meter lin3h94_tail lin3h95_scale lin3i22_rear lin3i43_size lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3xs6_z_w03_size lin3x03_mid lin3xs6_z_x07_four lin3x07_site lin3x08_plug lin3x08_ready lin3xs6_z_x14_line lin3x32_line lin3xs6_z_x32_line lin3x92_scan lin3xb4_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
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
From L3 Require Import lin3e35_kap lin3e223_place lin3e227_upper.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e223_place lin3e35_kap lin3e93_sweep.
From L3 Require Import lin3e716_iter lin3e93_sweep.
From L3 Require lin3exe_zline lin3ya0_z_exe_zline lin3xs8_lband lin3ya3_z_xs8_lstop.
Import lin3exe_zline lin3ya0_z_exe_zline.
From L3 Require Import lin3xs8_lline.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter lin3e716_seed.rootSeed.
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
Local Open Scope nat_scope.
Local Notation qeLift := lin3xs6_z_x07_four.qeLift.
Local Notation liftTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))))).
Local Open Scope nat_scope.
Theorem line_from_full_zero lowa lowb n0 z s m t0 wd hh rc cb lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=lin3x03_mid.cutDate m t0 in let f0:=lin3x32_line.slotFront t0 in
 let up:=upperP (S k) in let x0:=lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) (S QL) 0 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> S k=4*s+5 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+11 -> t0<=3 ->
 lin3x07_site.rootDatesV (S n) CR -> (forall Q,Q<CR -> lin3h05_origin.roomAtO true (S n) Q) -> lin3xs8_lband.fullLine (S n) ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP up)%Z ->
 lin3e659_bound.wideMarker (d0 (S n)) (r0 (S n)) (S QL)=0 -> (lin3e227_upper.tollL up<=x0)%Z -> (x0-lin3e227_upper.tollL up<=64*p4 up)%Z ->
 lin3xs6_z_x14_line.sizesLift (S n) (S z) CR ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx up) (f0,3) all fs -> List.last fs (f0,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S QL)+(up+3)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL CR f0 up x0 Ek Z1 Zc ES K17 Lf HD Big T0 RD Room FL ZeroQ J0 Toll FeeC Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (EL:level (S n)=4*s+5) by (rewrite <-ES;reflexivity).
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 assert (K9:9<=level (S n)) by exact (proj1 K17).
 assert (Irr:level (S n) mod 4=1) by (rewrite EL;replace (4*s+5) with (1+(s+1)*4) by (clear;lia);rewrite Nat.Div0.mod_add;reflexivity).
 assert (K4:k mod 4=0).
 { assert (E:k=(s+1)*4) by (clear - ES;lia). rewrite E. apply Nat.Div0.mod_mul. }
 pose proof (lin3x08_ready.ready_ordinary (S n) _ K7 RD) as Rd. pose proof RD as (Lim & _ & _ & Late). fold QL in Late.
 destruct (root_window0 (S n) (S z) CR all K1 Sz Late Gr) as (Lo & Hi).
 pose proof (high0 (S n) (S z) CR all K1 Sz Late Gr) as (_ & Hc).
 destruct (lin3xs6_z_x32_line.ordinary_guard (S n) m t0 QL FE _ _ T0 K7 Rd Lim (Nat.lt_le_incl _ _ Late) ZeroQ Big ltac:(discriminate) Lo Hi) as (Sl & Gd).
 assert (Pl:=lin3xb4_cap.plain_rootL (level (S n)) K7).
 assert (Bg:128<=up).
 { pose proof (proj1 (lin3e707_token.large_scale (S k) ltac:(clear - Ek;lia))) as S1. unfold up. rewrite lin3i43_size.up_eq. clear - S1. lia. }
 destruct (lin3h95_scale.root_lean (d0 (S n)) (r0 (S n)) (level (S n)) CR K7 eq_refl eq_refl eq_refl Pl
   (proj2 (lin3h70_root.bottom_readyL true (level (S n)) K7)) ltac:(change (level (S n)) with (S k);unfold CR,lin3x03_mid.cutDate;clear - Big;lia)) as (Cl & _).
 assert (Fee:lin3e717_paid.endBounds up (qeLift (S n)+up+1) (Z.to_N (x0-lin3e227_upper.tollL up))).
 { apply (lin3x92_scan.zero_fee (d0 (S n)) (r0 (S n)) CR (S QL) _ Pl Cl ltac:(clear - Late;lia) ltac:(clear;lia));
     [|exact J0|exact Toll|exact FeeC].
   change (dP (d0 (S n))) with up. change (upperP (level (S n))) with up in Hc. revert Hc. generalize (rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S (lastTurnL (level (S n))))) (lin3e714_train.limit up). clear. intros. lia. }
 refine (lin3ya0_z_ex6u_c_w09_stepr.pair_step_lowRR lowa lowb n0 z hh rc cb m CR (lin3x03_mid.cutRow (S n) m t0) wd (S QL) FE (qeLift (S n)+up+3)
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb (lin3x08_plug.root_ready (S n) m t0 T0 K7 HD Lim Room Rd) _ _ Start Run Out).
 - exact (lin3ya3_z_xs8_lstop.line_full_zero (S n) CR _ K7 RD Irr K9 FL J0 Toll Fee).
 - exact (line_rows_zero (S n) (S z) CR _ all K1 Sz Late Gr _ fs (f0,3) bb Sh Len Sl Free Last (proj1 Gd) (proj2 Gd)).
Qed.
