(* lin3ya0_z_exe_zline: lin3exe_zline, NO LEVEL CAP.  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e573_order lin3e584_row lin3e659_bound lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e717_paid lin3e93_sweep lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3ya0_z_ex6u_c_w09_stepr lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h70_root lin3h92_meter lin3h94_tail lin3h95_scale lin3i22_rear lin3i42_low lin3i43_size lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3r_rules lin3v05_band lin3v05_end lin3v13_link lin3xs6_z_v13_link lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w03_size lin3xs6_z_w03_size lin3x03_mid lin3x07_four lin3xs6_z_x07_four lin3x07_lend lin3xs6_z_x07_lend lin3x07_site lin3xs6_z_x07_site lin3x07_step lin3xs6_z_x07_step lin3x08_plug lin3xs6_z_x08_plug lin3x08_ready lin3xs6_z_x08_ready lin3x11_line lin3xs6_z_x11_line lin3x14_guard lin3xs6_z_x14_guard lin3x14_line lin3xs6_z_x14_line lin3x32_line lin3xs6_z_x32_line lin3x92_scan lin3xs6_z_x92_scan lin3xb4_cap lin3xb4_stop lin3xs6_z_xb4_stop.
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
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3exe_zline.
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
Section Sizes.
Variables (n z CR:nat) (v0:lin3e257_budget.fields) (ws:list lin3f27_fold.rowD).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (liftTurns n).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation qe0 := (qeLift n+upperP (level n)+3).
Local Notation d0 := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation limit := lin3e714_train.limit.
Hypothesis N : lin3xs6_z_x14_line.sizesLift n z CR.
Hypothesis Lt : CR<QL.
Hypothesis G0 : rowsGrow ws+rowGrow d0 r0 CR (S QL)+(up+3)<=8*T.
Lemma floor0 : Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe0.
Proof.
 destruct N as (H & _ & _ & _ & _ & _ & Q10).
 destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & _ & L2 & Hz & _). cbv zeta in Fp,Hx,L2,Hz.
 assert (H4:4*z<=P0K k) by (pose proof (lin3v06_coarse.level_system n z K) as (_ & FZ & _);cbv zeta in FZ;clear -FZ Fp;lia). rewrite lin3x14_line.qe_lift. pose proof (lin3xs6_z_x14_line.floor_arith _ _ _ _ _ _ L2 H Hz H4) as A. revert A Q10.
 generalize (u*(2*P0K k+5)) QL up. intros. lia.
Qed.
Lemma low0 : 2*T+(2*(3+z)+1)<=qe0+(S QL-CR)*(up+3).
Proof.
 assert (A:2*T+(2*(3+z)+1)<=qeLift n+(S (S QL)-CR)*(up+3)).
 { destruct N as (_ & _ & _ & H & D & _). destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
   rewrite lin3x14_line.qe_lift. pose proof (lin3x11_line.low_arith _ _ _ _ _ L2 H D) as A.
   assert (E:(S (S QL)-CR)*(up+3)+(S (S QL)-CR)=4*(S (S QL)-CR)*(2*P0K k+5)).
   { replace up with (4*(2*P0K k+2)+8) by reflexivity. ring. }
   revert A E Hz. generalize ((S (S QL)-CR)*(up+3)) (4*(S (S QL)-CR)*(2*P0K k+5)) (u*(2*P0K k+5)) QL (S (S QL)-CR). intros. lia. }
 replace (S (S QL)-CR) with (S (S QL-CR)) in A by (clear - Lt;lia).
 rewrite (Nat.mul_succ_l (S QL-CR)) in A. revert A. generalize ((S QL-CR)*(up+3)). clear. intros. lia.
Qed.
Lemma high0 : qe0+(rowsGrow ws+rowGrow d0 r0 CR (S QL))<=16*T /\ qe0+(rowsGrow ws+rowGrow d0 r0 CR (S QL))+16<=limit up.
Proof.
 destruct N as (_ & H & Q & _). destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & L1 & _ & Hz & F1 & _). cbv zeta in Fp,Hx,L1,Hz,F1.
 pose proof (lin3w03_size.limit_up k z K) as Lu.
 pose proof (lin3x11_line.high_arith _ _ _ _ L1 H) as A. pose proof (lin3x11_line.small_arith _ _ _ L1 ltac:(lia)) as B.
 rewrite lin3x14_line.qe_lift. revert Hx F1 Lu A B Q G0 Fp.
 generalize (u*(2*P0K k+5)) QL (limit up) T F (P0K k) (rowsGrow ws+rowGrow d0 r0 CR (S QL)) up. intros. split;lia.
Qed.
Theorem root_window0 : Pnx (dP d0)+39<=qe0-(2*(3+z)+1)+2*(3+z)+1 /\ qe0+rowGrow d0 r0 CR (S QL)+3<=limit (dP d0).
Proof.
 change (dP d0) with up. pose proof floor0 as A. pose proof (proj2 high0) as B. pose proof (lin3w03_size.root_floor k z) as C.
 revert A B C. generalize T qe0 (Pnx up) (limit up) (rowsGrow ws) (rowGrow d0 r0 CR (S QL)). clear. intros. lia.
Qed.
Theorem line_rows_zero (Rows:list lin3f27_fold.rowD->Prop) fs f0 bb :
 (forall wz,Rows wz -> wz=ws) -> length ws=3+z -> lin3xs6_z_x07_lend.frontV v0=f0 ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx up) f0 ws fs -> List.last fs f0=(lin3f27_link.F1,bb) ->
 lin3xs6_z_v13_link.rowGuardV 9 d0 r0 CR (lin3e259_index.markerAt 2 CR) (S QL) v0 (lin3f27_link.FE,3) (qe0-(2*(3+z)+1)+2*(3+z)+1) qe0 ->
 0<lin3e716_iter.savedCount d0 r0 CR (lin3e259_index.markerAt 2 CR) (S QL-CR) ->
 lin3xs6_z_x07_step.lineRowsV n CR v0 (S QL) z lin3f27_link.FE qe0 Rows.
Proof.
 intros Sh Len Fr Free Last Rg Pos. unfold lin3xs6_z_x07_step.lineRowsV. cbv zeta. intros wz M. rewrite (Sh wz M). clear wz M Sh.
 pose proof floor0 as Fl. pose proof high0 as (Hh & Hc). pose proof low0 as Lw.
 assert (Lo:Z.to_nat (10+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) (Pnx up)+39)<=qe0-(2*(3+z)+1)).
 { rewrite Len,(lin3i48_shape.scale_top k z). revert Fl. generalize T qe0. clear. intros. lia. }
 assert (Hi:qe0+rowGrow d0 r0 CR (S QL)+rowsGrow ws+4<=limit (Pnx up)).
 { pose proof (lin3i49_form.limit_mono up (Pnx up) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. revert Hc Lm.
   generalize qe0 (limit up) (limit (Pnx up)) (rowsGrow ws) (rowGrow d0 r0 CR (S QL)). clear. intros. lia. }
 destruct (lin3xs6_z_x14_guard.rows_all_two ws fs 10 (Pnx up) f0 _ _ Free Lo Hi) as (Ro & Rf).
 exists (qe0-(2*(3+z)+1)),qe0,bb. split;[|split;[exact Len|split]].
 - unfold lin3xs6_z_x07_lend.guardsLV. rewrite Len,Fr.
   split;[clear - Lt;lia|]. split;[discriminate|].
   split;[revert Fl;generalize T qe0;clear;intros;lia|]. split;[exact Rg|]. split;[exact Ro|exact Pos].
 - rewrite Fr,Rf. exact Last.
 - unfold lin3xs6_z_x07_lend.winV. rewrite Len. intros q' (_ & W2 & W3).
   cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP d0) with up in W3.
   revert Lw Hh W2 W3. generalize T qe0 ((S QL-CR)*(up+3)) (lin3i42_low.rowsLowG ws) (rowsGrow ws) (rowGrow d0 r0 CR (S QL)). clear. intros. lia.
Qed.
End Sizes.
Theorem line_from_lift_zero lowa lowb n0 z s m t0 wd hh rc cb lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=lin3x03_mid.cutDate m t0 in let f0:=lin3x32_line.slotFront t0 in
 let up:=upperP (S k) in let x0:=lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) (S QL) 0 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> S k=4*s+5 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+11 -> t0<=3 ->
 lin3x07_site.rootDatesV (S n) CR -> (forall Q,Q<CR -> lin3h05_origin.roomAtO true (S n) Q) -> lin3xs6_z_x07_four.fourLift (S n) ->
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
 - exact (lin3xs6_z_xb4_stop.line_stop_zero (S n) CR _ K7 RD Irr K9 FL J0 Toll Fee).
 - exact (line_rows_zero (S n) (S z) CR _ all K1 Sz Late Gr _ fs (f0,3) bb Sh Len Sl Free Last (proj1 Gd) (proj2 Gd)).
Qed.
