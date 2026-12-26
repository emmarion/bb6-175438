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
Section Ready.
Variables (n:nat) (C:nat) (v:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 7<=ka.
Hypothesis RR : rootReady n C.
Definition onReady (FbN:N) : lin3e636_ports.visitState := fun R u z c => C<=u /\ freeAtT n FbN R u z c.
Lemma ready_split (FbN:N) : lin3e666_tail.flexible up (onReady FbN).
Proof.
 intros R j z c T w [L H] E. split;[exact L|].
 unfold lin3h07_young.freeAtT,lin3e20_zone.denZ in *. cbv zeta in *. rewrite <-E. exact H.
Qed.
Theorem ready_walks (FbN:N) : lin3e674_clock.walkingVisits (dP d0) (lin3e570_row.rowIn d0 r0) QL (onReady FbN).
Proof.
 intros R j t c w T B [L H] Act.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 rewrite <-lin3h07_all.free_true in H.
 assert (FD:lin3h05_origin.first_dateO true ka<=j) by (exact (Nat.le_trans _ _ _ (proj1 RR) L)).
 destruct (lin3h92_walk.walk_budgetO true n FbN R j t c T w FD
   (lin3x03_budget.budget_beforeU n j K ltac:(clear - FD;lia) B) H Act) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[clear - L;lia|exact Fr].
Qed.
Theorem ready_refusal (FbN:N) (T:list run) (post:list lev) (c:Q*tape) ws X : 0<C ->
 lin3e505_clock.ordinary C v ->
 lin3e664_solid.intact d0 r0 C (markerAt 2 C) ->
 freeAtT n FbN T C (@lin3h15_e505_step.line true ka C v post) c ->
 runsZ (Pnx up) post T=rowsRuns ws X ->
 exists dst,c -[tm]->* dst /\ lin3x03_root.atRefusalV n C v FbN ws X dst.
Proof.
 intros C0 O So Far W0. pose proof RR as (Early & Keep & Late).
 assert (K7:7<=ka) by (clear - K;lia).
 assert (W:lin3e594_prefix.saved d0 r0 C (markerAt 2 C)= @lin3h15_e504_class.writes true ka C (markerAt 2 C)).
 { apply lin3h90_root.bottom_writesL;[clear - K;lia|exact C0]. }
 assert (Old:kept d0 r0 C (markerAt 2 C) T (@lin3h15_e505_step.line true ka C v post) (slotRuns (dP d0) v (runsZ (Pnx up) post T))).
 { split;[exact So|]. revert O. destruct v as [[[mm G] a] b]. intro O.
   pose proof (proj2 O) as Y. change (mm=markerAt 2 C) in Y. subst mm.
   unfold lin3e594_prefix.passGaps. rewrite W. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame,lin3e729_slots.slotRuns.
   cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 destruct (lin3h70_root.bottom_readyL true ka K7) as [V Rap].
 destruct (lin3e716_iter.run_kept (onReady FbN) d0 r0 C (markerAt 2 C) T _ c _ QL (QL-C) (ready_split FbN) (ready_walks FbN) V Rap
   (lin3e695_base.root_lined ka K7) Keep (conj (le_n _) Far) Old ltac:(clear - Late;lia)) as (T' & w & dst & Run & [_ At] & [I Wd]).
 replace (C+(QL-C)) with QL in At,I,Wd by (clear - Late;lia).
 assert (LC:savedCount d0 r0 C (markerAt 2 C) (QL-C)=wideMarker d0 r0 (QL-1)).
 { remember (QL-C) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|].
   cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia. }
 rewrite LC in I,Wd. rewrite W0 in Wd.
 exists dst. split;[exact Run|]. exists T',w. exact (conj At (conj I Wd)).
Qed.
End Ready.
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
Hypothesis Price : lin3x08_tick.occupiedL true ka CR.
Hypothesis Late : S CR<lastTurnL ka.
Lemma occ_over : lin3h68_root.firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Lemma occ_odd : CR mod 2=1.
Proof. exact (proj1 Price). Qed.
Lemma occ_ready : rootReady n (S CR).
Proof. exact (lin3x08_ready.ready_after n CR K occ_over occ_odd Late). Qed.
Local Opaque L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Lemma occ_slot : exists a:Z,(0<=a)%Z /\ lin3e288_reserve.rich up (rfd DL) /\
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
Local Transparent L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Lemma occ_row : @advance true ka CR (row 1)=row 2.
Proof. rewrite (lin3x03_quiet.quiet_last ka 1). reflexivity. Qed.
Theorem occ_step (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 lin3x03_root.rootAtC n m 1 FbN T post c ->
 exists dst,c -[tm]->+ dst /\ freeAtT n FbN T (S CR) (@lin3h15_e505_step.line true ka (S CR) (row 2) post) dst /\
  lin3e505_clock.ordinary (S CR) (row 2) /\ lin3e664_solid.intact d0 r0 (S CR) (markerAt 2 (S CR)).
Proof.
 intros (Far & O & Fu & _). destruct occ_slot as (a & A0 & Rich & Er).
 assert (Hg:(4100<=lin3e288_reserve.hold up (rfd DL) a)%N).
 { unfold lin3h15_e505_step.fundsAt in Fu. rewrite Er in Fu. exact (proj1 (proj2 Fu)). }
 destruct (lin3x08_tick.occ_walk true ka CR (rfd DL) a post T K occ_over Price Rich A0 Hg) as [Act So].
 rewrite <-Er,occ_row in Act.
 rewrite <-lin3h07_all.free_true in Far.
 assert (FD:lin3h05_origin.first_dateO true ka<=CR).
 { exact (lin3x03_site.date_early n CR K Lim Over). }
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 destruct (lin3h92_walk.walk_budgetO true n FbN T CR _ c T _ FD
   (lin3x03_budget.budget_beforeU n CR K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Far Act) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[exact Fr|].
 split;[|rewrite (lin3x05_slot.mark_odd CR occ_odd);exact So].
 pose proof (@lin3h15_e505_clock.next_ordinary true ka CR (row 1) O) as O2. rewrite occ_row in O2. exact O2.
Qed.
Theorem occ_refusal (FbN:N) (T:list run) (post:list lev) (c:Q*tape) ws X :
 @rowReady true ka DL (rfd (DL-2)) ->
 freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c ->
 runsZ (Pnx up) post T=rowsRuns ws X ->
 exists dst,c -[tm]->+ dst /\ lin3x03_root.atRefusalV n (lin3x03_mid.cutDate m 2) (lin3x03_mid.cutRow n m 2) FbN ws X dst.
Proof.
 intros Y Fr W.
 destruct (lin3x03_root.root_quietC n m 1 ltac:(clear;lia) HD K Lim Room FbN T post c Y Fr) as (c1 & R1 & A1).
 destruct (occ_step FbN T post c1 A1) as (c2 & R2 & F2 & O2 & S2).
 destruct (ready_refusal n (S CR) (row 2) K occ_ready FbN T post c2 ws X ltac:(clear;lia) O2 S2 F2 W) as (dst & R3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (evstep_progress_trans _ _ _ _ R1 R2) R3)|].
 unfold lin3x03_mid.cutRow,lin3x03_mid.cutDate. replace (2*(DL+2)+2) with (S CR) by (clear;lia). exact At.
Qed.
End Occ.
