(* lin3xs6_z_x10_root: lin3x10_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x10_root. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e34_tr lin3e35_kap lin3e41_tow lin3e570_row lin3e573_order lin3e594_prefix lin3e636_ports lin3e659_bound lin3e664_solid lin3e666_tail lin3e672_lean lin3e674_clock lin3e695_base lin3e695_edge lin3e696_rise lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e716_rear lin3e716_turn lin3e725_tag lin3e766_turn lin3e9_unit lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h07_all lin3h07_young lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_plan lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3h92_walk lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i38_kept lin3i39_tail lin3r_rules lin3x03_budget lin3x03_site lin3x03_tape lin3xs6_z_x03_tape lin3x07_site lin3xs6_z_x07_site lin3x08_ready lin3xs6_z_x08_ready lin3x08_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3h15_base lin3h15_e505_step.
From L3 Require Import lin3x10_root.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation QLn n := (lastTurnL (level n)).
Section G.
Variables (n:nat) (C:nat) (B:list run).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (low n).
Local Notation r0 := (seed n).
Local Notation QL := (lastTurnL ka).
Local Notation m0 := (S C/2).
Hypothesis K : 7<=ka.
Hypothesis RR : overReady n C.
Definition atRefusalG (FbN:N) (c:Q*tape) : Prop :=
 exists (T:list run) (post:list lev),
  freeAtT n FbN T QL post c /\ lin3e664_solid.intact d0 r0 QL (wideMarker d0 r0 (QL-1)) /\
  runsZ (dP d0) post T=trailRuns (passGaps d0 r0 QL (wideMarker d0 r0 (QL-1))) (rearAfter d0 r0 (S C) m0 (QL-S C) B).
Definition countG (mm:nat) : nat := savedCount d0 r0 (S C) m0 (mm-S C).
Definition rearG (mm:nat) : list run := rearAfter d0 r0 (S C) m0 (mm-S C) B.
Lemma count_lastG : countG QL=wideMarker d0 r0 (QL-1).
Proof.
 pose proof (proj2 (proj2 RR)) as Late. unfold countG. remember (QL-S C) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|].
 cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia.
Qed.
Lemma count_nextG : countG (S QL)=wideMarker d0 r0 QL.
Proof.
 pose proof (proj2 (proj2 RR)) as Late. unfold countG. replace (S QL-S C) with (S (QL-S C)) by (clear - Late;lia).
 cbn [lin3e716_iter.savedCount]. f_equal. clear - Late. lia.
Qed.
Theorem last_shiftG (FbN:N) (c:Q*tape) : atRefusalG FbN c ->
 exists (T1:list run) (post1:list lev) (dst:Q*tape), c -[tm]->+ dst /\
  lin3e664_solid.intact d0 r0 (S QL) (wideMarker d0 r0 QL) /\
  runsZ (dP d0) post1 T1=trailRuns (passGaps d0 r0 (S QL) (wideMarker d0 r0 QL)) (rearG (S QL)) /\
  lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) dst.
Proof.
 intros (T & post & Far & I & W). pose proof (proj2 (proj2 RR)) as Late.
 pose proof (conj I W:kept d0 r0 QL (wideMarker d0 r0 (QL-1)) T post _) as Kp.
 destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 pose proof (proj1 (proj2 RR) (QL-S C)) as Ck. fold (countG QL) in Ck.
 rewrite count_lastG in Ck. replace (S C+(QL-S C)) with QL in Ck by (clear - Late;lia).
 destruct Ck as (M & J & F & D & P).
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap (lin3e695_base.root_lined ka K) P Kp M J F D)
   as (Y & pre & T1 & post1 & Eq & Act & [I1 W1]).
 rewrite (lin3i38_kept.rear_last d0 r0 (S C) m0 QL _ Late) in W1.
 pose proof (lin3x03_site.free_split n FbN T QL post c Y pre Far Eq) as Far1.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Far1.
 assert (FD:lin3h05_origin.first_dateO true ka<=QL).
 { exact (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 RR) Late)). }
 destruct (lin3i39_tail.shift_first true n FbN Y QL pre c T1 post1 FD Far1 Act) as (dst & Run & Bs).
 exists T1,post1,dst. split;[exact Run|]. split;[exact I1|]. split;[exact W1|exact Bs].
Qed.
Definition lineStopG (M:N->Z) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 let sc:=countG (S QL) in
 0<sc /\ lin3e725_tag.pricesFit d0 r0 (S QL) sc /\ 64<=qe /\ qe+1+sc<=lin3e714_train.limit up ->
 forall (FbN:N) (c:Q*tape),atRefusalG FbN c ->
  exists dst:Q*tape,c -[tm]->+ dst /\
   lin3i03_meter.metAt (M FbN) (S n) (lin3xs6_z_h97_link.frontS 9 up fr (qe+sc)) (den (rearG (S QL))) dst.
Theorem stop_passG (M:N->Z) fr0 qe : lin3xs6_z_x07_site.passF n M fr0 qe -> lineStopG M (lin3x03_tape.settle fr0) qe.
Proof.
 intros Pa (Pos & Pf & Q0 & Lm) FbN c H.
 assert (Big:128<=up).
 { pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. }
 destruct (last_shiftG FbN c H) as (T1 & post1 & mid & Run1 & _ & W1 & Bs).
 unfold lin3e20_zone.denZ in Bs.
 destruct (Pa FbN (runsZ up post1 T1) mid Bs) as (mid2 & c' & Run2 & Cc & En).
 rewrite <-count_nextG in W1.
 destruct (lin3xs6_z_x03_tape.met_entered_frontF (M FbN) (S n) fr0 qe c' d0 r0 (S QL) (countG (S QL)) _ T1 post1 mid2
   eq_refl Big Pf Cc Pos Q0
   ltac:(change (upperP (S (S n)+2)) with up;revert Lm;clear;destruct fr0;cbn [lin3x03_tape.slack];intros;lia) W1 En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|exact At].
Qed.
End G.
