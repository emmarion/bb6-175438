(* lin3xs6_z_xk6_win: lin3xk6_win WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xk6_win. *)
From L3 Require lin3x31_line lin3xs6_z_x31_line lin3xk6_link lin3xs6_z_xk6_link lin3xk6_lend lin3xs6_z_xk6_lend lin3xk6_step lin3xs6_z_xk6_step lin3x11_rowm lin3xs6_z_x11_rowm lin3xb7_link lin3xs6_z_xb7_link lin3e41_tow.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i42_low lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3v05_band lin3v13_link lin3xs6_z_v13_link lin3w03_size lin3xs6_z_w03_size lin3x07_lend lin3xs6_z_x07_lend lin3x07_short lin3xs6_z_x07_short lin3x07_step lin3xs6_z_x07_step lin3x11_line lin3xs6_z_x11_line lin3x14_guard lin3xs6_z_x14_guard lin3x28_full lin3xs6_z_x28_full.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e35_kap.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3xk6_win.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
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
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation shortTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))).
Section Win.
Variables (n z CR qe:nat) (v0:lin3e257_budget.fields) (d:lin3e41_tow.ldat) (r:Z) (x m:nat) (w:lin3e257_budget.fields) (ws:list lin3f27_fold.rowD).
Local Notation dm := (d,r,S x,m,w).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation d0k := (lin3e257_measured.lowD (level n) 3).
Local Notation r0k := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation limit := lin3e714_train.limit.
Hypothesis K : level n=z+7.
Hypothesis N : lin3xs6_z_x31_line.sizesFull n z CR.
Hypothesis G : rowsGrow (dm::ws)+rowGrow d0k r0k CR (S QL)<=8*T.
Hypothesis E : qeShort n<=qe<=qeShort n+8.
Theorem line_rows_lean fr (Rows:list lin3f27_fold.rowD->Prop) fs (f0:lin3f27_link.front) bb :
 fr<>FV -> (forall wz,Rows wz -> wz=ws) -> length (dm::ws)=3+z -> lin3xs6_z_x07_lend.frontV v0=(f0,3) ->
 dP d=Pnx up -> 129<=dP d -> lin3xk6_link.leanShape d r x -> S x<m -> x/2<=S x/2 ->
 (forall lo hi,Pnx (dP d)+39<=lo -> hi+rowGrow d r (S x) m+4<=limit (dP d) -> lin3xs6_z_x11_rowm.rowGuardM 10 d r (S x) (x/2) m (f0,3) lo hi) ->
 lin3xs6_z_w03_size.rowsAll2 11 (Pnx (Pnx up)) (FV,3) ws fs -> List.last fs (FV,3)=(F1,bb) -> lin3xs6_z_x31_line.rootGuardFull n z CR qe v0 fr ->
 lin3xs6_z_xk6_step.lineRowsN n CR v0 (S QL) z fr qe dm (lin3xk6_link.leanRow d r x m) Rows.
Proof.
 intros Nf Sh Len Fr Ed Big Ls Um Hh Gm Free Last (Rg & Pos). unfold lin3xs6_z_xk6_step.lineRowsN. cbv zeta. intros wz M. rewrite (Sh wz M). clear wz M Sh.
 pose proof (lin3xs6_z_x31_line.floor_full n z CR qe (dm::ws) K N G E) as Fl. pose proof (lin3xs6_z_x31_line.high_full n z CR qe (dm::ws) K N G E) as (Hh2 & Hc).
 pose proof (lin3xs6_z_x31_line.low_full n z CR qe (dm::ws) K N G E) as Lw. pose proof N as (_ & _ & _ & _ & _ & Late).
 assert (Lo:Z.to_nat (10+Z.of_nat (length (dm::ws))-536870912)+(lin3f27_fold.liftP (length (dm::ws)) (Pnx up)+39)<=qe-(2*(3+z)+1)).
 { rewrite Len,(lin3i48_shape.scale_top (level n) z). revert Fl. generalize T qe. clear. intros. lia. }
 assert (Hi:qe+rowGrow d0k r0k CR (S QL)+rowsGrow (dm::ws)+4<=limit (Pnx up)).
 { pose proof (lin3i49_form.limit_mono up (Pnx up) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. revert Hc Lm.
   generalize qe (limit up) (limit (Pnx up)) (rowsGrow (dm::ws)) (rowGrow d0k r0k CR (S QL)). clear. intros. lia. }
 cbn [lin3f27_fold.rowsGrow] in Hi. cbn [length lin3f27_fold.liftP] in Lo. pose proof Lo as LoS. clear Lo. assert (Lo:lin3f27_fold.liftP (length ws) (Pnx (Pnx up))+39<=qe-(2*(3+z)+1)) by (clear -LoS;unfold lin3f27_fold.rowD in *;lia).
 assert (Lo2:Pnx (dP d)+39<=qe-(2*(3+z)+1)+2*length ws).
 { rewrite Ed. pose proof (lin3i49_form.lift_le (length ws) (Pnx (Pnx up))) as Le.
   refine (Nat.le_trans _ _ _ (proj1 (Nat.add_le_mono_r _ _ 39) Le) (Nat.le_trans _ _ _ Lo _)). apply Nat.le_add_r. }
 pose proof (Gm _ (qe+rowGrow d0k r0k CR (S QL)) Lo2 ltac:(rewrite Ed;clear - Hi;lia)) as Gd.
 destruct (lin3xs6_z_x14_guard.rows_all_two ws fs 11 (Pnx (Pnx up)) (FV,3) (qe-(2*(3+z)+1)) (qe+rowGrow d0k r0k CR (S QL)+rowGrow d r (S x) m) Free ltac:(clear -LoS;unfold lin3f27_fold.rowD in *;lia)) as (Ro & Rf).
 { pose proof (lin3i49_form.limit_mono (Pnx up) (Pnx (Pnx up)) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. clear - Hi Lm. lia. }
 exists (qe-(2*(3+z)+1)),qe,bb,(F1,bb). split;[|split;[exact Len|split;[reflexivity|]]].
 - unfold lin3xs6_z_xk6_lend.guardsLN. cbv zeta. pose proof Len as Len2. unfold lin3f27_fold.rowD in Len2 |- *. rewrite Len2,Fr.
   split;[exact Late|]. split;[exact Nf|].
   split;[revert Fl;generalize T qe;clear;intros;lia|]. split;[exact Rg|]. split;[|exact Pos].
   rewrite <-Ed. rewrite <-Ed in Ro. rewrite <-Last,<-Rf.
   exact (lin3xs6_z_xk6_link.link_lean 10 d r x m w (f0,3) _ _ _ ws Gd Big Ls Um Hh (lin3xs6_z_xb7_link.link_rows _ _ _ _ _ _ Ro)).
 - unfold lin3xs6_z_x07_lend.winV. pose proof Len as Len2. unfold lin3f27_fold.rowD in Len2 |- *. rewrite Len2. intros q' (_ & W2 & W3).
   cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP d0k) with up in W3.
   cbn [lin3f27_fold.rowsGrow] in Hh2.
   revert Lw Hh2 W2 W3. generalize T qe (((S QL)-CR)*(up+3)) (lin3i42_low.rowsLowG ws) (rowsGrow ws) (rowGrow d0k r0k CR (S QL)) (rowGrow d r (S x) m) ((m-S x)*(dP d+3)). clear. intros. lia.
Qed.
End Win.
