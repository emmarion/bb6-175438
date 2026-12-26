(* lin3xs6_z_exeb_lift: lin3exeb_lift WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3exeb_lift. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e395_band lin3e41_tow lin3e573_order lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3xs6_z_ex6u_c_w09_stepr lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i22_rear lin3i39_rows lin3i42_low lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3r_rules lin3v05_end lin3v13_link lin3xs6_z_v13_link lin3v19_floor lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w03_size lin3xs6_z_w03_size lin3x03_mid lin3x07_four lin3xs6_z_x07_four lin3x07_lend lin3xs6_z_x07_lend lin3x07_site lin3xs6_z_x07_site lin3x07_step lin3xs6_z_x07_step lin3x08_plug lin3xs6_z_x08_plug lin3x08_ready lin3xs6_z_x08_ready lin3x14_guard lin3xs6_z_x14_guard lin3x14_line lin3xs6_z_x14_line lin3x32_line lin3xs6_z_x32_line.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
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
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3exeb_lift.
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
Theorem stop_lift_any n CR v s : level n=4*s+5 -> 9<=level n -> lin3x07_site.rootDatesV n CR -> lin3xs6_z_x07_four.fourLift n ->
 lin3xs6_z_x07_site.lineStopV n CR v (fun FbN=>lin3e395_band.initial_width (S n) FbN) (S (S (lastTurnL (level n)))) (liftFront s) (lin3xs6_z_x07_four.qeLift n).
Proof.
 intros EL K9 RD B. assert (K:7<=level n) by (clear - K9;lia).
 assert (Irr:level n mod 4=1) by (rewrite EL;replace (4*s+5) with (1+(s+1)*4) by (clear;lia);rewrite Nat.Div0.mod_add;reflexivity).
 pose proof (lin3xs6_z_x07_four.line_stop_liftV n CR v K RD Irr K9 B) as H.
 rewrite (lin3x07_four.turns_four_even n s EL K9) in H. exact H.
Qed.
Section Rows.
Variables (n z CR:nat) (v0:lin3e257_budget.fields) (ws:list lin3f27_fold.rowD).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))))).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation mm := (S (S QL)).
Local Notation qe := (lin3xs6_z_x07_four.qeLift n).
Local Notation d0 := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation limit := lin3e714_train.limit.
Definition rootGuardF (fr:lin3f27_link.front) : Prop :=
 lin3xs6_z_v13_link.rowGuardV 9 d0 r0 CR (lin3e259_index.markerAt 2 CR) mm v0 (fr,3) (qe-(2*(3+z)+1)+2*(3+z)+1) qe /\
 0<lin3e716_iter.savedCount d0 r0 CR (lin3e259_index.markerAt 2 CR) (mm-CR).
Hypothesis N : lin3xs6_z_x14_line.sizesLift n z CR.
Hypothesis G : rowsGrow ws+rowGrow d0 r0 CR mm<=8*T.
Theorem rows_lift_front (fr:lin3f27_link.front) (Rows:list lin3f27_fold.rowD->Prop) fs f0 bb :
 (forall wz,Rows wz -> wz=ws) -> length ws=3+z -> fr<>lin3f27_link.FV -> lin3xs6_z_x07_lend.frontV v0=f0 ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx up) f0 ws fs -> List.last fs f0=(lin3f27_link.F1,bb) -> rootGuardF fr ->
 lin3xs6_z_x07_step.lineRowsV n CR v0 mm z fr qe Rows.
Proof.
 intros Sh Len Nf Fr Free Last (Rg & Pos). unfold lin3xs6_z_x07_step.lineRowsV. cbv zeta. intros wz M. rewrite (Sh wz M). clear wz M Sh.
 pose proof (lin3xs6_z_x14_line.floor_lift n z CR ws K N G) as Fl. pose proof (lin3xs6_z_x14_line.high_lift n z CR ws K N G) as (Hh & Hc). pose proof (lin3xs6_z_x14_line.low_lift n z CR ws K N G) as Lw. destruct N as (_ & _ & _ & _ & _ & Late & _).
 assert (Lo:Z.to_nat (10+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) (Pnx up)+39)<=qe-(2*(3+z)+1)).
 { rewrite Len,(lin3i48_shape.scale_top k z). revert Fl. generalize T qe. clear. intros. lia. }
 assert (Hi:qe+rowGrow d0 r0 CR mm+rowsGrow ws+4<=limit (Pnx up)).
 { pose proof (lin3i49_form.limit_mono up (Pnx up) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. revert Hc Lm.
   generalize qe (limit up) (limit (Pnx up)) (rowsGrow ws) (rowGrow d0 r0 CR mm). clear. intros. lia. }
 destruct (lin3xs6_z_x14_guard.rows_all_two ws fs 10 (Pnx up) f0 _ _ Free Lo Hi) as (Ro & Rf).
 exists (qe-(2*(3+z)+1)),qe,bb. split;[|split;[exact Len|split]].
 - unfold lin3xs6_z_x07_lend.guardsLV. rewrite Len,Fr.
   split;[exact Late|]. split;[exact Nf|].
   split;[revert Fl;generalize T qe;clear;intros;lia|]. split;[exact Rg|]. split;[exact Ro|exact Pos].
 - rewrite Fr,Rf. exact Last.
 - unfold lin3xs6_z_x07_lend.winV. rewrite Len. intros q' (_ & W2 & W3).
   cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP d0) with up in W3.
   revert Lw Hh W2 W3. generalize T qe ((mm-CR)*(up+3)) (lin3i42_low.rowsLowG ws) (rowsGrow ws) (rowGrow d0 r0 CR mm). clear. intros. lia.
Qed.
End Rows.
Theorem line_from_lift lowa lowb n0 z s m t0 wd hh rc cb lc lt qs hc P g ws all fs bb (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let CR:=lin3x03_mid.cutDate m t0 in let f0:=lin3x32_line.slotFront t0 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> S k=4*s+5 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=4*m+11 -> t0<=3 ->
 lin3x07_site.rootDatesV (S n) CR -> (forall Q,Q<CR -> lin3h05_origin.roomAtO true (S n) Q) -> lin3xs6_z_x07_four.fourLift (S n) ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) (S QL) 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3xs6_z_x14_line.sizesLift (S n) (S z) CR ->
 lin3ex6_mid.midOrbitR (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upperP (S k))) (f0,3) all fs -> List.last fs (f0,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) CR (S (S QL))<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL CR f0 Ek Z1 Zc ES K17 Lf HD Big T0 RD Room FL Zero Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (EL:level (S n)=4*s+5) by (rewrite <-ES;reflexivity).
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 assert (K4:k mod 4=0).
 { assert (E:k=(s+1)*4) by (clear - ES;lia). rewrite E. apply Nat.Div0.mod_mul. }
 pose proof (lin3x08_ready.ready_ordinary (S n) _ K7 RD) as Rd. pose proof RD as (Lim & _ & _ & Late). fold QL in Late.
 destruct (lin3xs6_z_x14_line.root_window (S n) (S z) CR all K1 Sz Gr) as (Lo & Hi). fold QL in Hi.
 destruct (lin3xs6_z_x32_line.ordinary_guard (S n) m t0 (S QL) (liftFront s) _ _ T0 K7 Rd Lim (Nat.lt_le_incl _ _ (Nat.lt_lt_succ_r _ _ Late)) Zero Big (front_free s) Lo Hi) as (Sl & Gd).
 refine (lin3xs6_z_ex6u_c_w09_stepr.pair_step_lowRR lowa lowb n0 z hh rc cb m CR (lin3x03_mid.cutRow (S n) m t0) wd (S (S QL)) (liftFront s) (lin3xs6_z_x07_four.qeLift (S n))
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb (lin3x08_plug.root_ready (S n) m t0 T0 K7 HD Lim Room Rd) _ _ Start Run Out).
 - exact (stop_lift_any (S n) CR _ s EL (proj1 K17) RD FL).
 - exact (rows_lift_front (S n) (S z) CR _ all K1 Sz Gr (liftFront s) _ fs (f0,3) bb Sh Len (front_free s) Sl Free Last Gd).
Qed.
