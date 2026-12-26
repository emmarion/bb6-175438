From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_solid lin3e675_zero lin3e695_base lin3e695_edge lin3e696_rise lin3e707_token lin3e716_iter lin3e716_rear lin3e716_turn lin3f27_fold lin3h05_origin lin3h07_all lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e525_plan lin3h17_e546_gate lin3h68_root lin3h70_root lin3h92_meter lin3i38_kept lin3i39_tail lin3r_rules lin3x03_root lin3x03_site lin3x03_tape lin3x05_slot lin3x07_site lin3x08_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h15_e504_hist lin3h15_e504_update lin3h15_e525_plan lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h15_base lin3h17_e546_gate.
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
Definition rootReady (n C:nat) : Prop :=
 let d0:=lin3e257_measured.lowD (level n) 3 in let r0:=@lin3h15_e504_hist.due true (level n) 0 in
 lin3h05_origin.first_dateO true (level n)<=C /\
 (forall t,lin3e716_iter.canKeep d0 r0 (C+t) (savedCount d0 r0 C (markerAt 2 C) t)) /\
 C<lastTurnL (level n).
Lemma ready_ordinary n C : 7<=level n -> lin3x07_site.rootDatesV n C -> rootReady n C.
Proof.
 intros K (Lim & Over & First & Late). split;[exact (lin3x03_site.date_early n C K Lim Over)|].
 split;[exact (lin3x03_site.root_keepU n C K Lim Over First)|exact Late].
Qed.
Lemma spentL (b:lin3h15_base.Line) k C :
 let d:=lin3e257_measured.lowD k 3 in let r:=@lin3h15_e504_hist.due b k 0 in
 7<=k -> lin3h68_root.firstOverL b k C -> (dM d<lin3e573_order.valueAt d r C (markerAt 2 C))%Z.
Proof.
 intros d r K H. unfold d,r. rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
 assert (M:markerAt 2 C<S C) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2) as X;clear - X;lia).
 unfold lin3h15_e504_update.mark. rewrite (@lin3h15_e504_hist.written_value b) by (first [exact M|clear - K;lia]).
 apply Z.nle_gt. intro N. apply (proj2 H).
 exact (proj2 (@lin3h17_e546_gate.limit_iff b k C ltac:(clear - K;lia)) N).
Qed.
Theorem next_gate (b:lin3h15_base.Line) k C :
 let d:=lin3e257_measured.lowD k 3 in let r:=@lin3h15_e504_hist.due b k 0 in
 7<=k -> lin3h68_root.firstOverL b k C -> C mod 2=1 ->
 lin3e675_zero.fitsRow d r (S C) (markerAt 2 (S C)) /\ lin3e663_drift.forced d r (S C).
Proof.
 intros d r K F Odd. destruct (lin3h70_root.bottom_readyL b k K) as [V A]. fold d in V,A. fold r in V.
 assert (M:markerAt 2 C<=C) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2) as X;
   pose proof (Nat.div_mod C 2 ltac:(lia)) as Y;clear - X Y Odd;lia).
 assert (H:(lin3e227_upper.tollL (dP d)<=lin3e570_row.rowPrice d r (S C))%Z).
 { change (lin3e227_upper.tollL (dP d)<=lin3e573_order.valueAt d r (S C) (S C/2))%Z.
   replace (S C/2) with (markerAt 2 C) by (unfold lin3e259_index.markerAt;rewrite Nat.add_1_r;reflexivity).
   exact (lin3e696_rise.large_next d r C _ V A ltac:(change (50<=68317413376)%Z;lia) M (spentL b k C K F)). }
 pose proof (proj2 (lin3e695_edge.first_iff d r (S C) V A) H) as T.
 split;[|exact (lin3e695_edge.forced_fit d r _ A T)].
 rewrite (lin3x05_slot.mark_odd C Odd). unfold lin3e259_index.markerAt. rewrite Nat.add_1_r. exact T.
Qed.
Lemma ready_after n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> C mod 2=1 -> S C<lastTurnL (level n) -> rootReady n (S C).
Proof.
 intros K F Odd Late. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k K) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age.
 destruct (next_gate true k C K F Odd) as [Fit Force].
 split.
 { clear - Age. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age. fold k. lia. }
 split;[|exact Late].
 refine (lin3e716_iter.keep_later (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (markerAt 2 (S C)) 0 V eq_refl Rap _ _ Fit Force _).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F ltac:(clear - L;lia) _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono (S C) (v+1) 2 ltac:(clear - L;lia))).
 - unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (S C+1) 2) as X. clear - X. lia.
 - intros Q j L J. pose proof (Nat.Div0.mul_div_le (S C) 2) as X.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X J L;lia)) ltac:(clear - X J L Age;lia)).
Qed.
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
  runsZ (dP d0) post1 T1=trailRuns (passGaps d0 r0 (S QL) (wideMarker d0 r0 QL)) (lin3x07_site.rearV n CR rootRow (S QL) (rowsRuns ws X)) /\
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
Theorem stop_of_passR (M:N->Z) fr0 qe : lin3x07_site.passF n M fr0 qe -> lin3x07_site.lineStopV n CR rootRow M (S QL) (lin3x03_tape.settle fr0) qe.
Proof.
 intros Pa (Pos & Pf & Q0 & Lm) FbN ws X c H.
 assert (Big:128<=up).
 { pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. }
 destruct (last_shiftR FbN ws X c H) as (T1 & post1 & mid & Run1 & _ & W1 & Bs).
 unfold lin3e20_zone.denZ in Bs.
 destruct (Pa FbN (runsZ up post1 T1) mid Bs) as (mid2 & c' & Run2 & Cc & En).
 rewrite <-(lin3x07_site.next_countV n CR Late) in W1.
 destruct (lin3x03_tape.met_entered_frontF (M FbN) (S n) fr0 qe c' d0 r0 (S QL) (lin3x07_site.countV n CR (S QL)) _ T1 post1 mid2
   eq_refl Big Pf Cc Pos Q0
   ltac:(change (upperP (S (S n)+2)) with up;revert Lm;clear;destruct fr0;cbn [lin3x03_tape.slack];intros;lia) W1 En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|exact At].
Qed.
End R.
Theorem stop_passR n CR v M fr0 qe : 7<=level n -> rootReady n CR -> lin3x07_site.passF n M fr0 qe ->
 lin3x07_site.lineStopV n CR v M (S (lastTurnL (level n))) (lin3x03_tape.settle fr0) qe.
Proof. intros K (A & B & E) P. exact (stop_of_passR n CR v K A B E M fr0 qe P). Qed.
Lemma ready_gate n C : rootReady n C -> lin3h05_origin.first_dateO true (level n)<=lastTurnL (level n).
Proof. intros (A & _ & B). exact (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ A B)). Qed.
