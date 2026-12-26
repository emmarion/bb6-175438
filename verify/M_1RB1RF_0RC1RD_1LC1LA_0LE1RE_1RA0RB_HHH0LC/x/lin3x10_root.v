From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e34_tr lin3e35_kap lin3e41_tow lin3e570_row lin3e573_order lin3e594_prefix lin3e636_ports lin3e659_bound lin3e664_solid lin3e666_tail lin3e672_lean lin3e674_clock lin3e695_base lin3e695_edge lin3e696_rise lin3e707_token lin3e714_train lin3e716_iter lin3e716_rear lin3e716_turn lin3e725_tag lin3e766_turn lin3e9_unit lin3f27_link lin3h05_origin lin3h07_all lin3h07_young lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_plan lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3h92_walk lin3h97_link lin3i03_meter lin3i38_kept lin3i39_tail lin3r_rules lin3x03_budget lin3x03_site lin3x03_tape lin3x07_site lin3x08_ready lin3x08_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3h15_base lin3h15_e505_step.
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
Definition overReady (n C:nat) : Prop :=
 lin3h05_origin.first_dateO true (level n)<=S C /\
 (forall t,lin3e716_iter.canKeep (low n) (seed n) (S C+t) (savedCount (low n) (seed n) (S C) (S C/2) t)) /\
 S C<QLn n.
Theorem ready_any n C : 7<=level n -> lin3h68_root.firstOverL true (level n) C -> S C<QLn n -> overReady n C.
Proof.
 intros K F Late. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k K) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age.
 assert (M:markerAt 2 C<=C).
 { unfold lin3e259_index.markerAt. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age.
   pose proof (Nat.Div0.mul_div_le (C+1) 2) as X. clear - X Age. lia. }
 assert (H:(lin3e227_upper.tollL (dP (lin3e257_measured.lowD k 3))<=lin3e570_row.rowPrice (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C))%Z).
 { change (lin3e227_upper.tollL (dP (lin3e257_measured.lowD k 3))<=lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (S C/2))%Z.
   replace (S C/2) with (markerAt 2 C) by (unfold lin3e259_index.markerAt;rewrite Nat.add_1_r;reflexivity).
   exact (lin3e696_rise.large_next _ _ C _ V Rap ltac:(change (50<=68317413376)%Z;lia) M (lin3x08_ready.spentL true k C K F)). }
 pose proof (proj2 (lin3e695_edge.first_iff _ _ (S C) V Rap) H) as Fit.
 pose proof (lin3e695_edge.forced_fit _ _ _ Rap Fit) as Force.
 split.
 { clear - Age. unfold lin3h15_base.first_date in Age. change (@lin3h15_base.irr true) with true in Age. fold k. lia. }
 split;[|exact Late].
 refine (lin3e716_iter.keep_later (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) (S C) (S C/2) 0 V eq_refl Rap _ _ Fit Force _).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F ltac:(clear - L;lia) _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono (S C) (v+1) 2 ltac:(clear - L;lia))).
 - pose proof (Nat.Div0.mul_div_le (S C) 2) as X. clear - X. lia.
 - intros Q j L J. pose proof (Nat.Div0.mul_div_le (S C) 2) as X.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X J L;lia)) ltac:(clear - X J L Age;lia)).
Qed.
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
Definition contactAt (T:list run) (z:list lev) : Prop :=
 exists w Y,lin3e672_lean.walks up (@lin3h15_e504_hist.due true ka C) z T w Y /\ kept d0 r0 (S C) m0 Y w B.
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
Definition onDate (FbN:N) : lin3e636_ports.visitState := fun R u z c => S C<=u /\ freeAtT n FbN R u z c.
Lemma date_split (FbN:N) : lin3e666_tail.flexible up (onDate FbN).
Proof.
 intros R j z c T w [L H] E. split;[exact L|].
 unfold lin3h07_young.freeAtT,lin3e20_zone.denZ in *. cbv zeta in *. rewrite <-E. exact H.
Qed.
Lemma date_walks (FbN:N) : lin3e674_clock.walkingVisits (dP d0) (lin3e570_row.rowIn d0 r0) QL (onDate FbN).
Proof.
 intros R j t c w T Bd [L H] Act.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in H.
 assert (FD:lin3h05_origin.first_dateO true ka<=j) by (exact (Nat.le_trans _ _ _ (proj1 RR) L)).
 destruct (lin3h92_walk.walk_budgetO true n FbN R j t c T w FD
   (lin3x03_budget.budget_beforeU n j K ltac:(clear - FD;lia) Bd) H Act) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[clear - L;lia|exact Fr].
Qed.
Theorem over_refusal (FbN:N) (T:list run) (z:list lev) (c:Q*tape) :
 lin3h05_origin.first_dateO true ka<=C -> freeAtT n FbN T C z c -> contactAt T z ->
 exists dst,c -[tm]->+ dst /\ atRefusalG FbN dst.
Proof.
 intros FD Fr (w & Y & Act & Kp). pose proof (proj2 (proj2 RR)) as Late. pose proof (proj1 (proj2 RR)) as Keep.
 rewrite (@lin3h15_e525_plan.amount_at true) in Act. rewrite <-lin3h07_all.free_true in Fr.
 destruct (lin3h92_walk.walk_budgetO true n FbN T C z c Y w FD
   (lin3x03_budget.budget_beforeU n C K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr Act) as (c1 & R1 & F1).
 rewrite lin3h07_all.free_true in F1.
 destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 destruct (lin3e716_iter.run_kept (onDate FbN) d0 r0 (S C) m0 Y w c1 B QL (QL-S C) (date_split FbN) (date_walks FbN) V Rap
   (lin3e695_base.root_lined ka K) Keep (conj (le_n _) F1) Kp ltac:(clear - Late;lia)) as (T' & w' & dst & Run & [_ At] & [I Wd]).
 replace (S C+(QL-S C)) with QL in At,I,Wd by (clear - Late;lia).
 fold (countG QL) in I,Wd. rewrite count_lastG in I,Wd.
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ R1 Run)|]. exists T',w'. exact (conj At (conj I Wd)).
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
   lin3i03_meter.metAt (M FbN) (S n) (lin3h97_link.frontS 9 up fr (qe+sc)) (den (rearG (S QL))) dst.
Theorem stop_passG (M:N->Z) fr0 qe : lin3x07_site.passF n M fr0 qe -> lineStopG M (lin3x03_tape.settle fr0) qe.
Proof.
 intros Pa (Pos & Pf & Q0 & Lm) FbN c H.
 assert (Big:128<=up).
 { pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. }
 destruct (last_shiftG FbN c H) as (T1 & post1 & mid & Run1 & _ & W1 & Bs).
 unfold lin3e20_zone.denZ in Bs.
 destruct (Pa FbN (runsZ up post1 T1) mid Bs) as (mid2 & c' & Run2 & Cc & En).
 rewrite <-count_nextG in W1.
 destruct (lin3x03_tape.met_entered_frontF (M FbN) (S n) fr0 qe c' d0 r0 (S QL) (countG (S QL)) _ T1 post1 mid2
   eq_refl Big Pf Cc Pos Q0
   ltac:(change (upperP (S (S n)+2)) with up;revert Lm;clear;destruct fr0;cbn [lin3x03_tape.slack];intros;lia) W1 En) as (dst & Run3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3)|exact At].
Qed.
End G.
Definition leanAtRoot (n C:nat) : Prop :=
 let x:=lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C) in
 (AP (upperP (level n))<x<lin3e227_upper.tollL (upperP (level n)))%Z.
Lemma half_even C : C mod 2=0 -> markerAt 2 C=C/2 /\ S C/2=C/2.
Proof.
 intro E. unfold lin3e259_index.markerAt. rewrite Nat.add_1_r.
 assert (S C/2=C/2);[|split;assumption].
 pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite E in D.
 symmetry. apply (Nat.div_unique (S C) 2 (C/2) 1);[lia|]. lia.
Qed.
Theorem lean_contact n C H (T:list run) post :
 7<=level n -> 0<C -> C mod 2=0 -> lin3h68_root.firstOverL true (level n) C -> leanAtRoot n C ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 (4096<=H)%N -> (KR (upperP (level n))+lin3e227_upper.tollL (upperP (level n))+4<=Z.of_N H)%Z ->
 contactAt n C (lin3e766_turn.spareRear (low n) (lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C)) H (runsZ (Pnx (upperP (level n))) post T))
  (runsZ (Pnx (upperP (level n))) post T) [(passGaps (low n) (seed n) C (markerAt 2 C)++[H],None,None)].
Proof.
 intros K C0 E F Pr Old Min Room. destruct (half_even C E) as [E1 E2].
 unfold leanAtRoot in Pr. rewrite E1 in *. set (k:=level n) in *.
 destruct (lin3h70_root.bottom_readyL true k K) as [V Rap].
 pose proof (lin3h70_root.bottom_ageL true k C K F) as Age.
 pose proof (Nat.Div0.mul_div_le C 2) as X.
 pose proof (lin3x08_ready.spentL true k C K F) as Sp. cbv zeta in Sp. rewrite E1 in Sp.
 destruct (lin3e766_turn.spare_turn (low n) (seed n) C H (runsZ (Pnx (upperP k)) post T) V Rap) as (w & Y & W & Kp).
 - intros v i L J B. refine (lin3x08_tick.bottom_landL true k C v i K F L _ B).
   unfold lin3e259_index.markerAt. exact (Nat.le_trans _ _ _ J (Nat.Div0.div_le_mono C (v+1) 2 ltac:(clear - L;lia))).
 - exact (lin3e695_base.root_lined k K).
 - intros Q j L J.
   rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
   exact (proj2 (@lin3h15_e504_class.marker_class true k (S Q) j ltac:(clear - K;lia) ltac:(clear - X J L;lia)) ltac:(clear - X J L Age;lia)).
 - exact Old.
 - exact Min.
 - exact Room.
 - split;[exact Sp|exact (proj2 Pr)].
 - exists w,Y. rewrite E2. fold k. split;[|exact Kp].
   rewrite <-(lin3h70_root.bottom_cashL true k C) by (clear - K;lia). exact W.
Qed.
Theorem lean_refusal n C H (FbN:N) (T:list run) post (c:Q*tape) :
 7<=level n -> C mod 2=0 -> lin3h68_root.firstOverL true (level n) C -> leanAtRoot n C -> S C<QLn n ->
 lin3h05_origin.first_dateO true (level n)<=C -> 0<C ->
 lin3e664_solid.intact (low n) (seed n) C (markerAt 2 C) ->
 (4096<=H)%N -> (KR (upperP (level n))+lin3e227_upper.tollL (upperP (level n))+4<=Z.of_N H)%Z ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true (level n) C (markerAt 2 C,H,None,None) post) c ->
 exists dst,c -[tm]->+ dst /\
  atRefusalG n C (lin3e766_turn.spareRear (low n) (lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C)) H (runsZ (Pnx (upperP (level n))) post T)) FbN dst.
Proof.
 intros K E F Pr Late FD C0 Old Min Room Fr.
 refine (over_refusal n C _ K (ready_any n C K F Late) FbN (runsZ (Pnx (upperP (level n))) post T) _ c FD _
   (lean_contact n C H T post K C0 E F Pr Old Min Room)).
 refine (lin3x03_site.free_split n FbN T C _ c _ _ Fr _).
 assert (W:lin3e594_prefix.saved (low n) (seed n) C (markerAt 2 C)=@lin3h15_e504_class.writes true (level n) C (markerAt 2 C)).
 { apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]. }
 unfold lin3e594_prefix.passGaps. rewrite W. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame.
 cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. reflexivity.
Qed.
