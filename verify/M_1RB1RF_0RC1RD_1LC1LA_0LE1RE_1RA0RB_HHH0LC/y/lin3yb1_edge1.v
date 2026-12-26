(* lin3yb1_edge1 (stage lin3yb1): THE LINE'S ROOT C = 4m+15 GOES OVER IN ONE VISIT, FOR EVERY PRICE WITH 15 A <= 352 X.  Written by work/lin3yb1/gen_edge.py from lin3xf3_root (third_step, third_refusal), with
   lin3yb1_edge0.over_routeEL and lin3xx6_mid.mid_walkE.   edge_refusal : lin3xf3_root.rootPartR at C+1, the slot thirdRow.  No level, no step bound. *)
From L3 Require lin3xf3_root lin3xx6_route lin3xx6_mid lin3yb1_edge0.
From L3 Require lin3ex6_open lin3ex6_mid lin3ex6_tie lin3x21_open.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e15_ucls lin3e20_zone lin3e221_loop lin3e223_place lin3e230_cost lin3e257_budget lin3e257_div lin3e257_measured lin3e259_index lin3e267_class lin3e288_reserve lin3e34_tr lin3e41_fin lin3e41_tow lin3e505_clock lin3e512_turn lin3e514_deficit lin3e525_tick lin3e549_bounds lin3e557_fields lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_head lin3e664_solid lin3e669_align lin3e672_lean lin3e716_iter lin3e716_rear lin3e729_slots lin3e772_bounds lin3e93_sweep lin3f27_fold lin3f27_link lin3h05_origin lin3h07_all lin3h07_young lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_clock lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_plan lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_range lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h51_adm lin3h68_root lin3h70_root lin3h90_root lin3h92_meter lin3h92_walk lin3i38_root lin3r_rules lin3v12_mid lin3w09_root lin3x03_budget lin3x03_mid lin3x03_quiet lin3x03_root lin3x03_site lin3x08_ready lin3x08_root lin3x93_return lin3x98_route lin3xb1_mid lin3xb1_scan lin3xf3_amount.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e93_sweep lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h15_e505_clock lin3e288_reserve lin3e505_clock lin3e525_tick lin3h15_e505_step lin3h15_e505_pay lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h42_rect lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation prefixAt := lin3e664_head.prefixAt.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation kept := lin3e716_rear.kept.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootReady := lin3x08_ready.rootReady.
Local Notation walks := lin3e672_lean.walks.
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lowD3 k := (lin3e257_measured.lowD k 3).
Local Notation bump := lin3i38_root.bump.
From L3 Require Import lin3e15_ucls.
Local Open Scope nat_scope.
Section Third.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation DL := (2*m+4).
Local Notation CR := (2*(DL+2)+3).
Local Notation row := (@lin3h16_e512_turn.lastRow true ka (DL+2) (rfd DL)).
Local Notation d0 := (lowD3 ka).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation fee := (@lin3h16_e507_seq.fee true ka (DL+2)).
Local Notation word := (@lin3h16_e512_turn.far true ka (DL+2) (rfd DL)).
Local Notation xC := (@lin3h15_e505_pay.exitPay true ka CR (S (S (DL+2)))).
Hypothesis K : 7<=ka.
Hypothesis HD : ka<=16*m+43.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<CR -> lin3h05_origin.roomAtO true n Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis Price : lin3xb1_scan.mergePriceL true ka CR.
Hypothesis Rt : (15*(12*Z.of_nat up+16+4*xC)<=352*4^Z.of_nat up)%Z.
Hypothesis Late : S CR<lastTurnL ka.
Lemma edge_over : firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Lemma edge_call : CR=lin3e549_bounds.callDate (S m) /\ lin3e557_fields.rootAge (S m)=DL+2.
Proof. unfold lin3e549_bounds.callDate,lin3e557_fields.rootAge. clear. lia. Qed.
Lemma edge_route : lin3xx6_route.routeE up xC fee.
Proof.
 destruct edge_call as (E1 & E2).
 pose proof (@lin3yb1_edge0.over_routeEL true ka (S m)) as R. cbv zeta in R. rewrite <-E1,E2 in R.
 refine (R K edge_over _ Rt). change (@lin3h16_e511_scale.spanT true (DL+2)) with (18+8*(DL+2)). clear - HD. lia.
Qed.
Lemma edge_sent : lin3h18_touch.callAmount ka (DL+2) (rfd DL)=lin3e525_tick.further up xC fee word.
Proof. reflexivity. Qed.
Theorem edge_step (FbN:N) (T:list run) (post:list lev) (c:Q*tape) (U T1:list run) (w:list lev) :
 freeAtT n FbN T CR (@lin3h15_e505_step.line true ka CR row post) c ->
 @lin3h15_e505_step.fundsAt true ka CR row ->
 runsZ (Pnx up) post T=U ->
 walks (Pnx up) (lin3h18_touch.callAmount ka (DL+2) (rfd DL)) [] U w T1 ->
 exists dst,c -[tm]->+ dst /\ freeAtT n FbN T1 (S CR) (@lin3h15_e505_step.line true ka (S CR) (startRow (S (S (DL+2))) (rfd (DL+2))) w) dst /\
  lin3e664_solid.intact d0 r0 (S CR) (markerAt 2 (S CR)).
Proof.
 intros Far Fu EU Act2. destruct (lin3xf3_root.third_mark m) as (M1 & M2).
 destruct (lin3xb1_scan.mid_scanL true ka CR K edge_over Price) as (Scan & LP & RL & New). cbv zeta in Scan,LP,RL,New.
 rewrite M1 in Scan,LP,RL,New.
 assert (C0:0<CR) by (clear;lia). assert (K6:6<=ka) by (clear - K;lia).
 assert (W1:lin3e594_prefix.saved d0 r0 CR (S (S (DL+2)))=@lin3h15_e504_class.writes true ka CR (S (S (DL+2)))) by (apply lin3h90_root.bottom_writesL;[exact K6|exact C0]).
 assert (W2:lin3e594_prefix.saved d0 r0 (S CR) (S (S (DL+2)))=@lin3h15_e504_class.writes true ka (S CR) (S (S (DL+2)))) by (apply lin3h90_root.bottom_writesL;[exact K6|clear;lia]).
 assert (CX:lin3e570_row.rowIn d0 r0 CR=@lin3h15_e504_hist.due true ka CR) by (apply lin3h70_root.bottom_cashL;exact K6).
 assert (XE:valueAt d0 r0 CR (S (S (DL+2)))=xC) by exact (lin3xf3_root.third_price n m K).
 assert (Sh:row=(S (S (DL+2)),lin3e525_tick.sixGap up,Some fee,Some word)) by exact (lin3h16_e512_turn.last_shape ka (DL+2) (rfd DL)).
 pose proof (lin3h17_e512_turn.restart_fields (LINE_:=true) ka (DL+2) (rfd DL)) as Re.
 rewrite Sh in Far,Fu.
 pose proof Scan as (_ & _ & _ & _ & _ & _ & Ou). cbv zeta in Ou. rewrite LP,XE in Ou.
 assert (Row:lin3xx6_mid.midRowE d0 (lin3e570_row.rowIn d0 r0 CR) (lin3e594_prefix.saved d0 r0 CR (S (S (DL+2)))) (lin3e525_tick.sixGap up) fee word).
 { split;[exact Scan|]. split;[rewrite W1;exact Fu|]. rewrite <-Ou. exact (conj edge_route (lin3xf3_root.third_gap n m K Lim)). }
 pose proof (lin3xx6_mid.mid_walkE d0 _ _ _ _ _ [] U w T1 Row) as Up. cbv zeta in Up. rewrite LP,XE in Up. change (dP d0) with up in Up,RL,LP. rewrite edge_sent in Act2. specialize (Up Act2).
 unfold lin3e525_tick.afterCarry in Up. rewrite RL,LP,XE,W1,W2,CX in Up.
 rewrite (@lin3h15_e525_plan.amount_at true) in Up.
 rewrite (lin3xf3_root.third_seen n m) in Far.
 assert (Fr1:freeAtT n FbN U CR [lin3e34_tr.lvOf up (@lin3h15_e504_class.writes true ka CR (S (S (DL+2))),lin3e525_tick.sixGap up,Some fee,Some word)] c).
 { refine (lin3x03_site.free_split n FbN T CR _ c _ _ Far _). cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. rewrite EU. reflexivity. }
 rewrite <-lin3h07_all.free_true in Fr1.
 assert (FD:lin3h05_origin.first_dateO true ka<=CR) by exact (lin3x03_site.date_early n CR K Lim Over).
 destruct (lin3h92_walk.walk_budgetO true n FbN U CR _ c T1 _ FD
   (lin3x03_budget.budget_beforeU n CR K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Fr1 Up) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[rewrite <-(lin3xf3_root.third_line n m);exact Fr|rewrite M2;exact New].
Qed.
End Third.
Definition edgeRootAt (n m:nat) : Prop :=
 let ka:=level n in let C:=lin3x03_mid.cutDate m 3 in let X:=(4^Z.of_nat (upperP ka))%Z in
 (forall Q,Q<C -> @rootLimit true ka Q) /\ ~ @rootLimit true ka C /\ lin3xb1_scan.mergePriceL true ka C /\
 (15*(12*Z.of_nat (upperP ka)+16+4*@lin3h15_e505_pay.exitPay true ka C (S (S (2*m+4+2))))<=352*X)%Z /\ S C<lastTurnL ka.
Lemma edge_root_ready n m : 7<=level n -> edgeRootAt n m -> rootReady n (S (lin3x03_mid.cutDate m 3)).
Proof. intros K (Lim & Over & Price & _ & Late). exact (lin3x08_ready.ready_after n (lin3x03_mid.cutDate m 3) K (conj Lim Over) (proj1 Price) Late). Qed.
Theorem edge_refusal n m ws : 7<=level n -> level n<=16*m+43 -> edgeRootAt n m ->
 (forall Q,Q<lin3x03_mid.cutDate m 3 -> lin3h05_origin.roomAtO true n Q) ->
 lin3xf3_root.visitedOnce (Pnx (upperP (level n))) (lin3e570_row.rowIn (lin3e41_fin.d3K (level n) 0 0 0) (@lin3h22_values.amountAt true (level n) 0) (S m)) ws ->
 lin3xf3_root.rootPartR n m (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m) ws (bump ws).
Proof.
 intros K HD At3 Room Vis FbN X c (T1 & post1 & Fr & Y & W2). pose proof At3 as (Lim & Over & Price & Rt & Late).
 destruct (lin3x03_root.root_quietC n m 3 ltac:(clear;lia) HD K Lim Room FbN T1 post1 c Y Fr) as (c1 & R1 & (Far & O & Fu & _)).
 rewrite (lin3xf3_root.third_row n m) in Far,O,Fu.
 destruct (Vis X) as (w & T2 & Act & End).
 pose proof (lin3xf3_amount.over_amountL (level n) 0 0 0 (S m) K ltac:(apply Lim;unfold lin3x03_mid.cutDate;clear;lia)) as Amt.
 replace (2*S m+4) with (2*m+4+2) in Amt by (clear;lia). replace (2*m+4+2-2) with (2*m+4) in Amt by (clear;lia).
 rewrite <-Amt in Act.
 destruct (edge_step n m K HD Lim Over Price Rt Late FbN T1 post1 c1 _ T2 w Far Fu W2 Act) as (c2 & R2 & F2 & S2).
 assert (O2:lin3e505_clock.ordinary (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m)).
 { pose proof (@lin3h15_e505_clock.next_ordinary true (level n) _ _ O) as N. rewrite (@lin3h17_e512_turn.restart_fields true) in N. exact N. }
 destruct (lin3x08_root.ready_refusal n (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m) K (edge_root_ready n m K At3) FbN T2 w c2 (bump ws) X ltac:(clear;lia) O2 S2 F2 End) as (dst & R3 & At).
 exists dst. split;[|exact At].
 exact (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ R2 R3))).
Qed.
