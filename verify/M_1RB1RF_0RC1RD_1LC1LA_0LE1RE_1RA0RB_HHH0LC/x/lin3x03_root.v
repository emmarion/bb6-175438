From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e318_three lin3e323_base lin3e323_land lin3e34_tr lin3e368_origin lin3e41_tow lin3e505_clock lin3e512_turn lin3e525_tick lin3e544_head lin3e570_row lin3e594_prefix lin3e636_ports lin3e659_bound lin3e664_prefix lin3e664_solid lin3e665_align lin3e666_tail lin3e674_clock lin3e675_turn lin3e675_zero lin3e695_base lin3e695_drop lin3e716_iter lin3e716_rear lin3e716_turn lin3e729_slots lin3f27_fold lin3f27_link lin3h05_origin lin3h07_all lin3h07_free lin3h07_young lin3h10_route lin3h13_zone lin3h14_open lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_plan lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h17_prefix lin3h18_cycle lin3h18_touch lin3h67_far lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3h92_walk lin3h93_rows lin3i36_line lin3i36_visit lin3i38_kept lin3i38_root lin3r_rules lin3x03_budget lin3x03_calls lin3x03_quiet lin3x03_site.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h07_free lin3h10_route lin3e512_turn lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3h14_open.
Import ListNotations.
From L3 Require Import lin3e505_clock lin3e525_tick lin3h13_zone lin3h15_base lin3h15_e505_step lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h17_prefix lin3h18_touch lin3h18_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Definition atRefusalV (n CR:nat) (v0:lin3e257_budget.fields) (FbN:N) (ws:list lin3f27_fold.rowD) (X:list run) (c:Q*tape) : Prop :=
 let d0:=lin3e257_measured.lowD (level n) 3 in let r0:=@lin3h15_e504_hist.due true (level n) 0 in let QL:=lastTurnL (level n) in
 exists (T:list run) (post:list lev),
  freeAtT n FbN T QL post c /\ lin3e664_solid.intact d0 r0 QL (wideMarker d0 r0 (QL-1)) /\
  runsZ (dP d0) post T=lin3e20_zone.trailRuns (lin3e594_prefix.passGaps d0 r0 QL (wideMarker d0 r0 (QL-1)))
   (rearAfter d0 r0 CR (markerAt 2 CR) (QL-CR) (slotRuns (dP d0) v0 (rowsRuns ws X))).
Section Root.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Local Notation DL := (2*m+4).
Variable t0 : nat.
Hypothesis T0 : t0<=3.
Hypothesis HD : ka<=16*m+43.
Local Notation CR := (2*(DL+2)+t0).
Local Notation rootRow := (@lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) t0).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (markerAt 2 CR).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<CR -> lin3h05_origin.roomAtO true n Q.
Lemma lim_call : forall Q, Q<=2*DL+3 -> @rootLimit true ka Q.
Proof. intros Q H. apply Lim. clear - H. lia. Qed.
Lemma room_call : forall Q, Q<=2*DL+3 -> lin3h05_origin.roomAtO true n Q.
Proof. intros Q H. apply Room. clear - H. lia. Qed.
Definition rootAtC (FbN:N) (T:list run) (post:list lev) (c:Q*tape) : Prop :=
  freeAtT n FbN T CR (@lin3h15_e505_step.line true ka CR rootRow post) c /\
  lin3e505_clock.ordinary CR rootRow /\ @lin3h15_e505_step.fundsAt true ka CR rootRow /\
  lin3e544_head.solid up (@lin3h15_e504_class.writes true ka CR mR).
Theorem root_quietC (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 @rowReady true ka DL (rfd (DL-2)) ->
 freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c ->
 exists dst, c -[tm]->* dst /\ rootAtC FbN T post dst.
Proof.
 intros Y Fr.
 assert (SD:ka+7<=@lin3h16_e511_scale.spanT true DL) by (change (@lin3h16_e511_scale.spanT true DL) with (18+8*DL);clear - HD;lia).
 destruct (@lin3x03_quiet.quiet_bill true ka DL _ post t0
   ltac:(clear - K;lia) SD T0 Lim Y) as (Up & Bl & O3 & B3 & So).
 rewrite (@lin3h16_e512_turn.last_shape true) in Up. cbv beta iota in Up.
 match type of Up with _ = ?z1 =>
   assert (Fr2:freeAtT n FbN T (2*(DL+2)) z1 c) end.
 { rewrite <-Up. replace (2*(DL+2)) with (S (2*DL+3)) by (clear;lia). exact Fr. }
 clear Fr Up.
 destruct (Nat.eq_dec t0 0) as [E0|E0].
 { revert Bl O3 B3 So. unfold rootAtC. rewrite E0. intros Bl O3 B3 So. exists c. split;[constructor|].
   split;[|exact (conj O3 (conj B3 So))].
   replace (2*(DL+2)+0) with (2*(DL+2)) by (clear;lia). exact Fr2. }
 pose proof (lin3h17_prefix.bills_testsF ka t0 (2*(DL+2)) _ _ true 0 0 Bl) as T1.
 pose proof (lin3h13_zone.tests_route _ _ _ _ _ _ _ _ _ _ _ _ T1) as T2. clear T1 Bl.
 rewrite <-lin3h07_all.free_true in Fr2.
 destruct (lin3h07_free.free_actionsF true n FbN T (fun J=>lineT ka J) (2*(DL+2)) t0 true 0 _ true _ c (lin3h10_route.lineT_point n)
   ltac:(change (lin3e368_origin.origin true) with 1;clear;lia) (Room (2*(DL+2)+t0-1) ltac:(clear - E0;lia))
   (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0 T2) Fr2) as (dst2 & Run2 & Far2).
 rewrite lin3h07_all.free_true in Far2.
 exists dst2. split;[exact Run2|]. split;[|exact (conj O3 (conj B3 So))]. exact Far2.
Qed.
Theorem last_callC d2 r2 (FbN:N) (T:list run) (post:list lev) (c:Q*tape) (sc:nat) (B:list run) :
 dP d2=Pnx up -> lin3e664_prefix.viable d2 r2 -> lin3e318_three.rapid d2 -> lin3e695_drop.linedUp d2 ->
 lin3e716_iter.canKeep d2 r2 m sc ->
 callAmount ka DL (rfd (DL-2))=lin3e570_row.rowIn d2 r2 m ->
 lin3i36_line.callV n FbN T m post c -> kept d2 r2 m sc T post B ->
 exists T' post' dst, c -[tm]->+ dst /\ freeAtT n FbN T' (S (2*DL+3)) (paidRoot DL::post') dst /\
  @rowReady true ka DL (rfd (DL-2)) /\
  kept d2 r2 (S m) (wideMarker d2 r2 m) T' post' (lin3e716_rear.putRear d2 r2 m sc B).
Proof.
 intros HP V Rap Li (M & J & F & Dg & P) EA [Far Y] Old.
 destruct (lin3e716_turn.turn_kept _ _ _ _ _ _ _ V Rap Li P Old M J F Dg) as (Yw & pre & T1 & post1 & Eq & Act & End).
 rewrite HP in Eq,Act.
 destruct (lin3x03_calls.root_carryU n (2*DL+3) K lim_call room_call FbN T T1 Yw DL post pre post1 _ c ltac:(clear;lia) ltac:(clear - HD;lia) ltac:(clear;lia)
   Y EA Eq Act Far) as (dst & Run & Fr).
 exists T1,post1,dst. exact (conj Run (conj Fr (conj Y End))).
Qed.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis First : lin3h68_root.rootFirstL true ka CR.
Lemma over_root : lin3h68_root.firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Theorem root_keptC (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 rootAtC FbN T post c ->
 kept d0 r0 CR mR T (@lin3h15_e505_step.line true ka CR rootRow post) (slotRuns (dP d0) rootRow (runsZ (Pnx up) post T)).
Proof.
 intros (Far & O & _ & So).
 assert (W:lin3e594_prefix.saved d0 r0 CR mR= @lin3h15_e504_class.writes true ka CR mR).
 { apply lin3h90_root.bottom_writesL;clear - K;lia. }
 revert O. destruct rootRow as [[[mm G] a] b]. intro O.
 pose proof (proj2 O) as X. change (mm=mR) in X. subst mm.
 split;[unfold lin3e664_solid.intact;rewrite W;exact So|].
 unfold lin3e594_prefix.passGaps. rewrite W. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame,lin3e729_slots.slotRuns.
 cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
Lemma root_longC : lin3e665_align.durable d0 r0 CR.
Proof.
 assert (K7:7<=ka) by (clear - K;lia).
 intros v i L J B.
 pose proof (lin3h70_root.bottom_ageL true ka CR K7 over_root) as Age.
 destruct (lin3e323_land.bottom_ledger ka 3 ltac:(clear - K;lia)) as (_ & _ & _ & Act & _).
 apply Act;[|exact B].
 rewrite lin3h70_root.bottom_priceL by (clear - K;lia).
 pose proof (Nat.Div0.mul_div_le CR 2) as H.
 assert (I1:i<S v) by (clear - L J H;lia).
 assert (I2: @lin3h15_base.first_date true ka+S i<=S v) by (clear - L J Age H;lia).
 exact (proj2 (@lin3h15_e504_class.marker_class true ka (S v) i ltac:(clear - K;lia) I1) I2).
Qed.
Definition onLineC (FbN:N) : lin3e636_ports.visitState := fun R u z c => CR<=u /\ freeAtT n FbN R u z c.
Lemma line_splitC (FbN:N) : lin3e666_tail.flexible up (onLineC FbN).
Proof.
 intros R j z c T w [L H] E. split;[exact L|].
 unfold lin3h07_young.freeAtT,lin3e20_zone.denZ in *. cbv zeta in *. rewrite <-E. exact H.
Qed.
Theorem last_walkC (FbN:N) :
 lin3e674_clock.walkingVisits (dP d0) (lin3e570_row.rowIn d0 r0) QL (onLineC FbN).
Proof.
 intros R j t c w T B [L H] Act.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 rewrite <-lin3h07_all.free_true in H.
 assert (FD:lin3h05_origin.first_dateO true ka<=j)
   by (exact (Nat.le_trans _ _ _ (lin3x03_site.date_early n CR K Lim Over) L)).
 destruct (lin3h92_walk.walk_budgetO true n FbN R j t c T w FD
   (lin3x03_budget.budget_beforeU n j K ltac:(clear - FD;lia) B) H Act) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[clear - L;lia|exact Fr].
Qed.
Theorem root_keepC (t:nat) : lin3e716_iter.canKeep d0 r0 (CR+t) (savedCount d0 r0 CR mR t).
Proof.
 assert (K7:7<=ka) by (clear - K;lia).
 destruct (lin3h70_root.root_onceL true ka CR 0 K7 over_root First) as (Fit & Win). cbv zeta in Fit,Win.
 destruct (lin3h70_root.bottom_readyL true ka K7) as [V Rap].
 pose proof (lin3e675_turn.turn_forces _ _ _ Rap
   (lin3e675_zero.all_turns d0 r0 0 CR _ V eq_refl Rap Win CR ltac:(clear;lia))) as F.
 exact (lin3e716_iter.keep_later d0 r0 CR mR 0 V eq_refl Rap root_longC
   ltac:(unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (CR+1) 2) as HH;clear - HH;lia)
   Fit F (lin3h70_root.root_marksL true ka CR K7 over_root) t).
Qed.
Theorem root_runC (FbN:N) (t:nat) (T:list run) (post:list lev) (c:Q*tape) :
 CR+t<=QL -> rootAtC FbN T post c ->
 exists T' post' dst, c -[tm]->* dst /\ freeAtT n FbN T' (CR+t) post' dst /\
  kept d0 r0 (CR+t) (savedCount d0 r0 CR mR t) T' post'
   (rearAfter d0 r0 CR mR t (slotRuns (dP d0) rootRow (runsZ (Pnx up) post T))).
Proof.
 intros E H. pose proof (root_keptC FbN T post c H) as Old.
 assert (K7:7<=ka) by (clear - K;lia).
 destruct (lin3h70_root.bottom_readyL true ka K7) as [V Rap].
 destruct (lin3e716_iter.run_kept (onLineC FbN) d0 r0 CR mR T _ c _ QL t (line_splitC FbN) (last_walkC FbN) V Rap
   (lin3e695_base.root_lined ka K7) root_keepC (conj (le_n _) (proj1 H)) Old E) as (T' & w & dst & Run & [_ At] & Kp).
 exists T',w,dst. exact (conj Run (conj At Kp)).
Qed.
Hypothesis Late : CR<QL.
Local Notation atRefusalK := (lin3x03_site.atRefusalC n CR rootRow).
Lemma last_count : savedCount d0 r0 CR mR (QL-CR)=wideMarker d0 r0 (QL-1).
Proof.
 remember (QL-CR) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|].
 cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia.
Qed.
Theorem to_refusalV d2 r2 (l:list (ldat*Z)) (h:nat) (FbN:N) (R:list run) (t:list lev) (c:Q*tape) ws :
 lin3i38_kept.cutsK (Pnx up) (lin3i36_line.callG n) ((d2,r2)::l) h m m ws ->
 callAmount ka DL (rfd (DL-2))=lin3e570_row.rowIn d2 r2 m ->
 ka<=16*h+43 ->
 lin3i36_visit.stackV (lin3i36_line.callV n FbN) ((d2,r2)::l) R h t c ->
 exists dst, c -[tm]->+ dst /\
  atRefusalV n CR rootRow FbN (lin3i38_root.bump ws) (runsZ (lin3i38_kept.topP (Pnx up) ((d2,r2)::l)) t R) dst.
Proof.
 intros C EA HU S0.
 pose proof (lin3x03_calls.stack_from h _ _ _ _ _ _ (le_n h) S0) as S1.
 destruct (lin3i38_kept.cascade_bottomK d2 r2 l _ _ h m m ws (lin3x03_calls.callW n h FbN) R t c C
   (lin3x03_calls.call_visitsU n (2*DL+3) K lim_call room_call h HU FbN m ltac:(clear;lia)) S1)
   as (u & fv & ws' & T & post & c1 & Ews & Hu & Run1 & (_ & St) & Kp & HP & Vi & Ra & Li & Next).
 subst ws. symmetry in HP.
 pose proof (lin3i38_kept.keep_last d2 r2 u _ m Hu Next) as CK.
 destruct (last_callC d2 r2 FbN T post c1 _ _ HP Vi Ra Li CK EA St Kp) as (T1 & post1 & c2 & Run2 & Fr & Y & Kp2).
 rewrite (lin3i38_kept.rear_last d2 r2 u _ m _ Hu) in Kp2.
 pose proof (lin3i38_kept.kept_word d2 r2 u (S m) _ T1 post1 _ _ ltac:(clear - Hu;lia) Kp2
   ltac:(replace (S m-u) with (S (m-u)) by (clear - Hu;lia);cbn [lin3e716_iter.savedCount];f_equal;clear - Hu;lia)) as W2.
 rewrite HP in W2.
 destruct (root_quietC FbN T1 post1 c2 Y Fr) as (c3 & Run3 & At3).
 destruct (root_runC FbN (QL-CR) T1 post1 c3 ltac:(clear - Late;lia) At3) as (T' & w & dst & Run4 & At & [I W]).
 replace (CR+(QL-CR)) with QL in At,I,W by (clear - Late;lia). rewrite last_count in I,W.
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) (evstep_trans _ _ _ _ Run3 Run4))|].
 exists T',w. split;[exact At|]. split;[exact I|].
 cbn [lin3i38_root.bump lin3f27_fold.rowsRuns] in W |- *. refine (eq_trans W _).
 exact (f_equal (fun B=>lin3e20_zone.trailRuns (lin3e594_prefix.passGaps d0 r0 QL (wideMarker d0 r0 (QL-1))) (rearAfter d0 r0 CR mR (QL-CR) (slotRuns (dP d0) rootRow B))) W2).
Qed.
Hypothesis Ev : Nat.even t0=true.
Lemma ev_root : exists h, CR=2*h.
Proof. apply Nat.even_spec in Ev. destruct Ev as (h & E). exists (DL+2+h). rewrite E at 1. clear. lia. Qed.
Lemma half_root : mR=CR/2.
Proof.
 destruct ev_root as (hh & Eh). unfold lin3e259_index.markerAt.
 pose proof (Nat.div_mod (CR+1) 2 ltac:(clear;lia)) as A1. pose proof (Nat.mod_upper_bound (CR+1) 2 ltac:(clear;lia)) as A2.
 pose proof (Nat.div_mod CR 2 ltac:(clear;lia)) as A3. pose proof (Nat.mod_upper_bound CR 2 ltac:(clear;lia)) as A4.
 revert A1 A2 A3 A4. generalize ((CR+1)/2) ((CR+1) mod 2) (CR/2) (CR mod 2). clear - Eh. intros. lia.
Qed.
Theorem root_refusalC (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 rootAtC FbN T post c ->
 exists dst, c -[tm]->* dst /\ atRefusalK FbN [] (runsZ (Pnx up) post T) dst.
Proof.
 intro H. destruct (root_runC FbN (QL-CR) T post c ltac:(clear - Late;lia) H) as (T' & w & dst & Run & At & [I W]).
 replace (CR+(QL-CR)) with QL in At,I,W by (clear - Late;lia).
 exists dst. split;[exact Run|]. exists T',w. split;[exact At|]. rewrite last_count in I,W. split;[exact I|].
 cbn [lin3f27_fold.rowsRuns]. refine (eq_trans W _).
 apply lin3h93_rows.full_rowsE;[exact half_root|clear - Late;lia|symmetry;exact last_count].
Qed.
Theorem to_refusalC d2 r2 (l:list (ldat*Z)) (h:nat) (FbN:N) (R:list run) (t:list lev) (c:Q*tape) ws :
 lin3i38_kept.cutsK (Pnx up) (lin3i36_line.callG n) ((d2,r2)::l) h m m ws ->
 callAmount ka DL (rfd (DL-2))=lin3e570_row.rowIn d2 r2 m ->
 ka<=16*h+43 ->
 lin3i36_visit.stackV (lin3i36_line.callV n FbN) ((d2,r2)::l) R h t c ->
 exists dst, c -[tm]->+ dst /\
  atRefusalK FbN (lin3i38_root.bump ws) (runsZ (lin3i38_kept.topP (Pnx up) ((d2,r2)::l)) t R) dst.
Proof.
 intros C EA HU S0.
 pose proof (lin3x03_calls.stack_from h _ _ _ _ _ _ (le_n h) S0) as S1.
 destruct (lin3i38_kept.cascade_bottomK d2 r2 l _ _ h m m ws (lin3x03_calls.callW n h FbN) R t c C
   (lin3x03_calls.call_visitsU n (2*DL+3) K lim_call room_call h HU FbN m ltac:(clear;lia)) S1)
   as (u & fv & ws' & T & post & c1 & Ews & Hu & Run1 & (_ & St) & Kp & HP & Vi & Ra & Li & Next).
 subst ws. symmetry in HP.
 pose proof (lin3i38_kept.keep_last d2 r2 u _ m Hu Next) as CK.
 destruct (last_callC d2 r2 FbN T post c1 _ _ HP Vi Ra Li CK EA St Kp) as (T1 & post1 & c2 & Run2 & Fr & Y & Kp2).
 rewrite (lin3i38_kept.rear_last d2 r2 u _ m _ Hu) in Kp2.
 pose proof (lin3i38_kept.kept_word d2 r2 u (S m) _ T1 post1 _ _ ltac:(clear - Hu;lia) Kp2
   ltac:(replace (S m-u) with (S (m-u)) by (clear - Hu;lia);cbn [lin3e716_iter.savedCount];f_equal;clear - Hu;lia)) as W2.
 rewrite HP in W2.
 destruct (root_quietC FbN T1 post1 c2 Y Fr) as (c3 & Run3 & At3).
 destruct (root_refusalC FbN T1 post1 c3 At3) as (dst & Run4 & T' & w & At & I & W).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) (evstep_trans _ _ _ _ Run3 Run4))|].
 exists T',w. split;[exact At|]. split;[exact I|].
 cbn [lin3i38_root.bump lin3f27_fold.rowsRuns] in W |- *. refine (eq_trans W _).
 exact (f_equal (rowRuns d0 r0 CR QL rootRow) W2).
Qed.
End Root.
