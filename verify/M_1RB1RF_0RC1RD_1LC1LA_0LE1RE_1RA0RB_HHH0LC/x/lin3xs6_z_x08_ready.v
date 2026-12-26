(* lin3xs6_z_x08_ready: lin3x08_ready WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x08_ready. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_solid lin3e675_zero lin3e695_base lin3e695_edge lin3e696_rise lin3e707_token lin3e716_iter lin3e716_rear lin3e716_turn lin3f27_fold lin3h05_origin lin3h07_all lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e525_plan lin3h17_e546_gate lin3h68_root lin3h70_root lin3h92_meter lin3i38_kept lin3i39_tail lin3r_rules lin3x03_root lin3x03_site lin3x03_tape lin3xs6_z_x03_tape lin3x05_slot lin3x07_site lin3xs6_z_x07_site lin3x08_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h15_e504_hist lin3h15_e504_update lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h15_base lin3h17_e546_gate.
From L3 Require Import lin3x08_ready.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation kept := lin3e716_rear.kept.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Section R.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (markerAt 2 CR).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 7<=ka.
Hypothesis Early : lin3h05_origin.first_dateO true ka<=CR.
Hypothesis Keep : forall t,lin3e716_iter.canKeep d0 r0 (CR+t) (savedCount d0 r0 CR mR t).
Hypothesis Late : CR<QL.
Theorem last_shiftR (FbN:N) ws X (c:Q*tape) :
 lin3x03_root.atRefusalV n CR rootRow FbN ws X c ->
 exists (T1:list run) (post1:list lev) (dst:Q*tape), c -[tm]->+ dst /\
  lin3e664_solid.intact d0 r0 (S QL) (wideMarker d0 r0 QL) /\
  runsZ (dP d0) post1 T1=trailRuns (passGaps d0 r0 (S QL) (wideMarker d0 r0 QL)) (lin3xs6_z_x07_site.rearV n CR rootRow (S QL) (rowsRuns ws X)) /\
  lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) dst.
Proof.
 intros (T & post & Far & I & W).
 assert (K7:7<=ka) by (clear - K;lia).
 pose proof (lin3x03_site.last_countU n CR Late) as Lc.
 pose proof (conj I W:kept d0 r0 QL (wideMarker d0 r0 (QL-1)) T post _) as Kp.
 destruct (lin3h70_root.bottom_readyL true ka K7) as [V Rap].
 pose proof (Keep (QL-CR)) as Ck.
 rewrite Lc in Ck.
 replace (CR+(QL-CR)) with QL in Ck by (clear - Late;lia).
 destruct Ck as (M & J & F & D & P).
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap (lin3e695_base.root_lined ka K7) P Kp M J F D)
   as (Y & pre & T1 & post1 & Eq & Act & [I1 W1]).
 rewrite (lin3i38_kept.rear_last d0 r0 CR mR QL _ Late) in W1.
 pose proof (lin3x03_site.free_split n FbN T QL post c Y pre Far Eq) as Far1.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 rewrite <-lin3h07_all.free_true in Far1.
 assert (FD:lin3h05_origin.first_dateO true ka<=QL).
 { exact (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ Early Late)). }
 destruct (lin3i39_tail.shift_first true n FbN Y QL pre c T1 post1 FD Far1 Act) as (dst & Run & Bs).
 exists T1,post1,dst. split;[exact Run|]. split;[exact I1|]. split;[exact W1|exact Bs].
Qed.
Theorem stop_of_passR (M:N->Z) fr0 qe : lin3xs6_z_x07_site.passF n M fr0 qe -> lin3xs6_z_x07_site.lineStopV n CR rootRow M (S QL) (lin3x03_tape.settle fr0) qe.
Proof.
 intros Pa (Pos & Pf & Q0 & Lm) FbN ws X c H.
 assert (Big:128<=up).
 { pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. }
 destruct (last_shiftR FbN ws X c H) as (T1 & post1 & mid & Run1 & _ & W1 & Bs).
 unfold lin3e20_zone.denZ in Bs.
 destruct (Pa FbN (runsZ up post1 T1) mid Bs) as (mid2 & c' & Run2 & Cc & En).
 rewrite <-(lin3xs6_z_x07_site.next_countV n CR Late) in W1.
 destruct (lin3xs6_z_x03_tape.met_entered_frontF (M FbN) (S n) fr0 qe c' d0 r0 (S QL) (lin3xs6_z_x07_site.countV n CR (S QL)) _ T1 post1 mid2
   eq_refl Big Pf Cc Pos Q0
   ltac:(change (upperP (S (S n)+2)) with up;revert Lm;clear;destruct fr0;cbn [lin3x03_tape.slack];intros;lia) W1 En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|exact At].
Qed.
End R.
Theorem stop_passR n CR v M fr0 qe : 7<=level n -> rootReady n CR -> lin3xs6_z_x07_site.passF n M fr0 qe ->
 lin3xs6_z_x07_site.lineStopV n CR v M (S (lastTurnL (level n))) (lin3x03_tape.settle fr0) qe.
Proof. intros K (A & B & E) P. exact (stop_of_passR n CR v K A B E M fr0 qe P). Qed.
