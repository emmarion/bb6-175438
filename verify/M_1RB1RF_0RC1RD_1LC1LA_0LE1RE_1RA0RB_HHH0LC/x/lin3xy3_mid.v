From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_gate lin3e257_measured lin3e259_index lin3e288_reserve lin3e323_base lin3e34_tr lin3e41_tow lin3e505_clock lin3e512_turn lin3e525_tick lin3e570_row lin3e573_order lin3e594_prefix lin3e636_ports lin3e659_bound lin3e664_solid lin3e666_tail lin3e669_align lin3e674_clock lin3e695_base lin3e716_iter lin3e716_rear lin3e729_slots lin3f27_fold lin3h05_origin lin3h07_all lin3h07_young lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_clock lin3h15_e505_step lin3h15_e525_plan lin3h16_e507_seq lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_call lin3h18_cycle lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3h92_walk lin3r_rules lin3x03_budget lin3x03_mid lin3x03_quiet lin3x03_root lin3x03_site lin3x05_slot lin3x08_ready lin3x08_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3h15_e505_clock lin3e288_reserve lin3e505_clock lin3e525_tick lin3h15_e505_step lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_call lin3h18_cycle.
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
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootReady := lin3x08_ready.rootReady.
From L3 Require lin3x08_root lin3x08_plug lin3xy3_scan lin3w09_root lin3w08_occ lin3x03_mid.
(* lin3xy3_mid (stage lin3xy3; written by work/lin3xy3/gen.py from lin3xt1_lroot): THE LINE'S OCCUPIED ROOT AT C = 4m+13 IN THE MIDDLE BAND: arrival and refusal, the visit lin3xy3_scan.mid_walk in the place of band_walk. *)
Section Occ.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Local Notation DL := (2*m+4).
Local Notation CR := (2*(DL+2)+1).
Local Notation row t := (@lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) t).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Hypothesis HD : ka<=16*m+43.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<CR -> lin3h05_origin.roomAtO true n Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis Price : lin3xy3_scan.midL true ka CR.
Hypothesis Late : S CR<lastTurnL ka.
Lemma band_over : lin3h68_root.firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Lemma band_odd : CR mod 2=1.
Proof. exact (proj1 (proj2 Price)). Qed.
Lemma band_ready : rootReady n (S CR).
Proof. exact (lin3x08_ready.ready_after n CR K band_over band_odd Late). Qed.
Lemma band_slot : exists a:Z,(0<=a)%Z /\ lin3e288_reserve.rich up (rfd DL) /\
 row 1=(markerAt 2 CR,lin3e525_tick.sixGap up,Some (lin3e288_reserve.hold up (rfd DL) a),@None N).
Proof.
 exists (lin3e257_gate.outR d0 (@due true ka (2*(DL+2))) (DL+2)).
 assert (K7:7<=ka) by (clear - K;lia).
 split;[|split].
 - destruct (lin3h70_root.bottom_readyL true ka K7) as [V _].
   assert (E:lin3e257_gate.outR d0 (@due true ka (2*(DL+2))) (DL+2)=lin3e573_order.valueAt d0 r0 (2*(DL+2)) (DL+2)).
   { rewrite <-(lin3h70_root.bottom_cashL true ka (2*(DL+2))) by (clear - K;lia). reflexivity. }
   rewrite E. pose proof (lin3e669_align.floor_value d0 r0 (2*(DL+2)) (DL+2) V ltac:(clear;lia)) as X.
   pose proof (proj1 V) as (_ & _ & _ & LO & _). exact (Z.le_trans _ _ _ LO X).
 - apply (@lin3h18_call.refund_rich true ka DL K7).
   + change (@lin3h16_e511_scale.spanT true DL) with (18+8*DL). clear - HD. lia.
   + apply Lim. clear. lia.
 - assert (E:markerAt 2 CR=S (DL+2)).
   { unfold lin3e259_index.markerAt. replace (CR+1) with (S (DL+2)*2) by (clear;lia). apply Nat.div_mul. discriminate. }
   rewrite E. reflexivity.
Qed.
Lemma band_row : @advance true ka CR (row 1)=row 2.
Proof. rewrite (lin3x03_quiet.quiet_last ka 1). reflexivity. Qed.
Theorem band_step (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 lin3x03_root.rootAtC n m 1 FbN T post c ->
 exists dst,c -[tm]->+ dst /\ freeAtT n FbN T (S CR) (@lin3h15_e505_step.line true ka (S CR) (row 2) post) dst /\
  lin3e505_clock.ordinary (S CR) (row 2) /\ lin3e664_solid.intact d0 r0 (S CR) (markerAt 2 (S CR)).
Proof.
 intros (Far & O & Fu & _). destruct band_slot as (a & A0 & Rich & Er).
 assert (Hg:(4100<=lin3e288_reserve.hold up (rfd DL) a)%N).
 { unfold lin3h15_e505_step.fundsAt in Fu. rewrite Er in Fu. exact (proj1 (proj2 Fu)). }
 destruct (lin3xy3_scan.mid_walk true ka CR (rfd DL) a post T K band_over Price Rich A0 Hg) as [Act So].
 rewrite <-Er,band_row in Act.
 rewrite <-lin3h07_all.free_true in Far.
 assert (FD:lin3h05_origin.first_dateO true ka<=CR).
 { exact (lin3x03_site.date_early n CR K Lim Over). }
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 destruct (lin3h92_walk.walk_budgetO true n FbN T CR _ c T _ FD
   (lin3x03_budget.budget_beforeU n CR K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Far Act) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[exact Fr|].
 split;[|rewrite (lin3x05_slot.mark_odd CR band_odd);exact So].
 pose proof (@lin3h15_e505_clock.next_ordinary true ka CR (row 1) O) as O2. rewrite band_row in O2. exact O2.
Qed.
Theorem band_refusal (FbN:N) (T:list run) (post:list lev) (c:Q*tape) ws X :
 @rowReady true ka DL (rfd (DL-2)) ->
 freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c ->
 runsZ (Pnx up) post T=rowsRuns ws X ->
 exists dst,c -[tm]->+ dst /\ lin3x03_root.atRefusalV n (lin3x03_mid.cutDate m 2) (lin3x03_mid.cutRow n m 2) FbN ws X dst.
Proof.
 intros Y Fr W.
 destruct (lin3x03_root.root_quietC n m 1 ltac:(clear;lia) HD K Lim Room FbN T post c Y Fr) as (c1 & R1 & A1).
 destruct (band_step FbN T post c1 A1) as (c2 & R2 & F2 & O2 & S2).
 destruct (lin3x08_root.ready_refusal n (S CR) (row 2) K band_ready FbN T post c2 ws X ltac:(clear;lia) O2 S2 F2 W) as (dst & R3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (evstep_progress_trans _ _ _ _ R1 R2) R3)|].
 unfold lin3x03_mid.cutRow,lin3x03_mid.cutDate. replace (2*(DL+2)+2) with (S CR) by (clear;lia). exact At.
Qed.
End Occ.
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Definition midAt n m : Prop :=
 (forall Q,Q<4*m+13 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (4*m+13) /\
 lin3xy3_scan.midL true (level n) (4*m+13) /\
 4*m+14<lin3h92_meter.lastTurnL (level n).
Theorem root_middle n m : 7<=level n -> level n<=16*m+43 -> midAt n m ->
 (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true n Q) ->
 lin3w09_root.rootPart n m (cutDate m 2) (cutRow n m 2).
Proof.
 intros K HD (Lim & Over & Pr & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 destruct (band_refusal n m K HD) with (FbN:=FbN) (T:=T1) (post:=post1) (c:=c) (ws:=ws) (X:=X) as (dst & Run & At).
 - rewrite lin3x08_plug.date_one. exact Lim.
 - rewrite lin3x08_plug.date_one. exact Room.
 - rewrite lin3x08_plug.date_one. exact Over.
 - rewrite lin3x08_plug.date_one. exact Pr.
 - rewrite lin3x08_plug.date_one. replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
 - exact Y.
 - exact Fr.
 - exact W2.
 - exists dst. split;[exact (progress_evstep _ _ _ Run)|exact At].
Qed.
Lemma mid_ready_at n m : 7<=level n -> midAt n m -> rootReady n (cutDate m 2).
Proof.
 intros K (Lim & Over & _ & Late). rewrite lin3x08_plug.date_two. apply (lin3x08_ready.ready_after n (4*m+13) K).
 - split;[exact Lim|exact Over].
 - exact (lin3x08_plug.odd_one m).
 - replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
Qed.
