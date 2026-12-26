(* lin3xs6_z_x07_site: lin3x07_site WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x07_site. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e594_prefix lin3e659_bound lin3e664_solid lin3e695_base lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e716_rear lin3e716_turn lin3e725_tag lin3e729_slots lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h07_all lin3h15_e504_hist lin3h15_e525_plan lin3h17_e546_gate lin3h68_root lin3h70_root lin3h92_meter lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i38_kept lin3i39_tail lin3r_rules lin3x03_root lin3x03_site lin3x03_tape lin3xs6_z_x03_tape.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h17_e546_gate.
From L3 Require Import lin3x07_site.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation kept := lin3e716_rear.kept.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Section V.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (markerAt 2 CR).
Local Notation QL := (lastTurnL ka).
Definition countV (mm:nat) : nat := savedCount d0 r0 CR mR (mm-CR).
Definition rearV (mm:nat) (B:list run) : list run := rearAfter d0 r0 CR mR (mm-CR) (slotRuns (dP d0) rootRow B).
Definition prefixV (mm qe:nat) : Prop :=
 0<countV mm /\ lin3e725_tag.pricesFit d0 r0 mm (countV mm) /\ 64<=qe /\ qe+1+countV mm<=lin3e714_train.limit up.
Definition passedV (M:Z) (mm:nat) (fr:lin3f27_link.front) (qe:nat) (ws:list lin3f27_fold.rowD) (X:list run) (dst:Q*tape) : Prop :=
 lin3i03_meter.metAt M (S n) (lin3xs6_z_h97_link.frontS 9 up fr (qe+countV mm)) (den (rearV mm (rowsRuns ws X))) dst.
Definition lineStopV (M:N->Z) (mm:nat) (fr:lin3f27_link.front) (qe:nat) : Prop :=
 prefixV mm qe -> forall (FbN:N) ws X (c:Q*tape),
  lin3x03_root.atRefusalV n CR rootRow FbN ws X c ->
  exists dst:Q*tape,c -[tm]->+ dst /\ passedV (M FbN) mm fr qe ws X dst.
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis First : lin3h68_root.rootFirstL true ka CR.
Hypothesis Late : CR<QL.
Lemma next_countV : countV (S QL)=wideMarker d0 r0 QL.
Proof.
 unfold countV. replace (S QL-CR) with (S (QL-CR)) by (clear - Late;lia).
 cbn [lin3e716_iter.savedCount]. f_equal. clear - Late. lia.
Qed.
Theorem last_shiftV (FbN:N) ws X (c:Q*tape) :
 lin3x03_root.atRefusalV n CR rootRow FbN ws X c ->
 exists (T1:list run) (post1:list lev) (dst:Q*tape), c -[tm]->+ dst /\
  lin3e664_solid.intact d0 r0 (S QL) (wideMarker d0 r0 QL) /\
  runsZ (dP d0) post1 T1=trailRuns (passGaps d0 r0 (S QL) (wideMarker d0 r0 QL)) (rearV (S QL) (rowsRuns ws X)) /\
  lin3i39_tail.beforeShiftO true n FbN QL (denZ up post1 T1) dst.
Proof.
 intros (T & post & Far & I & W).
 assert (K7:7<=ka) by (clear - K;lia).
 pose proof (lin3x03_site.last_countU n CR Late) as Lc.
 pose proof (conj I W:kept d0 r0 QL (wideMarker d0 r0 (QL-1)) T post _) as Kp.
 destruct (lin3h70_root.bottom_readyL true ka K7) as [V Rap].
 pose proof (lin3x03_site.root_keepU n CR K Lim Over First (QL-CR)) as Ck.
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
 { exact (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (lin3x03_site.date_early n CR K Lim Over) Late)). }
 destruct (lin3i39_tail.shift_first true n FbN Y QL pre c T1 post1 FD Far1 Act) as (dst & Run & Bs).
 exists T1,post1,dst. split;[exact Run|]. split;[exact I1|]. split;[exact W1|exact Bs].
Qed.
Definition passF (M:N->Z) (fr0:lin3f27_link.front) (qe:nat) : Prop :=
 forall (FbN:N) (Rr:list run) (c:Q*tape),
  lin3i39_tail.beforeShiftO true n FbN QL (den Rr 0inf) c ->
  exists (dst:Q*tape) c',c -[tm]->+ dst /\ (c'=3 \/ (fr0=lin3f27_link.F1 /\ c'=5)) /\
   lin3xs6_z_x03_tape.enteredF (M FbN) (S n) fr0 (qe+lin3x03_tape.slack fr0) c' Rr dst.
Theorem stop_of_pass (M:N->Z) fr0 qe : passF M fr0 qe -> lineStopV M (S QL) (lin3x03_tape.settle fr0) qe.
Proof.
 intros Pa (Pos & Pf & Q0 & Lm) FbN ws X c H.
 assert (Big:128<=up).
 { pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. }
 destruct (last_shiftV FbN ws X c H) as (T1 & post1 & mid & Run1 & _ & W1 & Bs).
 unfold lin3e20_zone.denZ in Bs.
 destruct (Pa FbN (runsZ up post1 T1) mid Bs) as (mid2 & c' & Run2 & Cc & En).
 rewrite <-next_countV in W1.
 destruct (lin3xs6_z_x03_tape.met_entered_frontF (M FbN) (S n) fr0 qe c' d0 r0 (S QL) (countV (S QL)) _ T1 post1 mid2
   eq_refl Big Pf Cc Pos Q0
   ltac:(change (upperP (S (S n)+2)) with up;revert Lm;clear;destruct fr0;cbn [lin3x03_tape.slack];intros;lia) W1 En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|exact At].
Qed.
End V.
Theorem stop_passV n CR v M fr0 qe : 7<=level n -> rootDatesV n CR -> passF n M fr0 qe ->
 lineStopV n CR v M (S (lastTurnL (level n))) (lin3x03_tape.settle fr0) qe.
Proof. intros K (A & B & D & E) P. exact (stop_of_pass n CR v K A B D E M fr0 qe P). Qed.
