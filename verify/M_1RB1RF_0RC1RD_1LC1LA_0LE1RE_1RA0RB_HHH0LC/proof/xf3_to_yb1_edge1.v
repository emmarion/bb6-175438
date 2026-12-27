(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e224_to_e483_uniform e227_to_e335_child
 e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e272_to_h69_last e27_to_e38_up
 e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e409_to_h50_bridge e445_to_i49_final e491_to_e706_join e499_to_e512_hit e610_to_h07_all
 e645_to_x17_dig e648_to_x93_return e674_to_i47_put e678_to_e716_rear e697_to_h22_four e732_to_v12_mid e774_to_xy4_slot2 ex6u_to_xb1_scan
 ex6u_to_xt1_lroot f17_to_h93_rows h18_to_h32_touch h20_to_h30_restart h92_to_x75_band i42_to_xy3_slot x11_to_xt2_root.
From L3 Require lin3yb1_edge0.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation valueAt := lin3e573_order.valueAt.

Module lin3xf3_root.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h07_all lin3e93_sweep lin3e223_place lin3h05_origin lin3e512_turn
 lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin lin3h15_e505_clock lin3e288_reserve lin3e505_clock lin3e525_tick
 lin3h15_e505_step lin3h15_e505_pay lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h36_four
 lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Notation lowD3 k := (lin3e257_measured.lowD k 3).
Import lin3e15_ucls.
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
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Lemma third_row : @lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) 3=row.
Proof.
 unfold lin3h16_e512_turn.lastRow. cbn [lin3x03_quiet.quietRow].
 replace (S (S (2*(DL+2)))) with (2*(DL+2)+2) by (clear;lia). replace (S (2*(DL+2))) with (2*(DL+2)+1) by (clear;lia). reflexivity.
Qed.
Lemma third_mark : markerAt 2 CR=S (S (DL+2)) /\ markerAt 2 (S CR)=S (S (DL+2)).
Proof.
 split;unfold lin3e259_index.markerAt;symmetry;[apply (Nat.div_unique _ 2 _ 0)|apply (Nat.div_unique _ 2 _ 1)];clear;lia.
Qed.
Lemma third_gap : (0<=lin3e230_cost.thirdGap up word)%Z.
Proof.
 pose proof (@lin3xf3_amount.over_thirdL true ka (S m) K ltac:(apply Lim;clear;lia)) as H.
 replace (2*S (S m)+2) with (DL+2) in H by (clear;lia). replace (2*S m+2) with DL in H by (clear;lia). exact H.
Qed.
Lemma third_line w : lin3e34_tr.lvOf up (@lin3h15_e504_class.writes true ka (S CR) (S (S (DL+2))),(Z.to_N (lin3e257_div.token up xC fee)-2)%N,@None N,@None N)::w=
 @lin3h15_e505_step.line true ka (S CR) (startRow (S (S (DL+2))) (rfd (DL+2))) w.
Proof. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame,startRow,lin3h17_e512_turn.refund,lin3h16_e512_range.payout. reflexivity. Qed.
Lemma third_seen G a b z : @lin3h15_e505_step.line true ka CR (S (S (DL+2)),G,a,b) z=lin3e34_tr.lvOf up (@lin3h15_e504_class.writes true ka CR (S (S (DL+2))),G,a,b)::z.
Proof. reflexivity. Qed.
Lemma third_price : valueAt d0 r0 CR (S (S (DL+2)))=xC.
Proof.
 assert (CX:lin3e570_row.rowIn d0 r0 CR=@lin3h15_e504_hist.due true ka CR) by (apply lin3h70_root.bottom_cashL;clear - K;lia).
 unfold lin3h15_e505_pay.exitPay. rewrite <-CX. reflexivity.
Qed.
End Third.
Definition thirdRow (n m:nat) : lin3e257_budget.fields := startRow (S (S (2*m+4+2))) (@lin3h17_e512_turn.refund true (level n) (2*m+4+2)).
End lin3xf3_root.

Module lin3yb1_edge1.
(* The line's root C = 4m+15 goes over in one visit, for every price with 15 A <= 352 X (edge_step). edgeRootAt : this root, in the level's own numbers. *)
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h07_all lin3e93_sweep lin3e223_place lin3h05_origin lin3e512_turn
 lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin lin3h15_e505_clock lin3e288_reserve lin3e505_clock lin3e525_tick
 lin3h15_e505_step lin3h15_e505_pay lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h36_four
 lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootReady := lin3x08_ready.rootReady.
Local Notation walks := lin3e672_lean.walks.
Local Notation firstOverL := lin3h68_root.firstOverL.
Local Opaque lin3e227_relay.balanceAt.
Local Notation lowD3 k := (lin3e257_measured.lowD k 3).
Import lin3e15_ucls.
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
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis Price : lin3xb1_scan.mergePriceL true ka CR.
Hypothesis Rt : (15*(12*Z.of_nat up+16+4*xC)<=352*4^Z.of_nat up)%Z.
Hypothesis Late : S CR<lastTurnL ka.
Lemma edge_over : firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Lemma edge_call : CR=lin3e549_bounds.callDate (S m) /\ lin3e557_fields.rootAge (S m)=DL+2.
Proof. unfold lin3e549_bounds.callDate,lin3e557_fields.rootAge. clear. lia. Qed.
Lemma edge_route : lin3e582_route.childReady (2*S up+2) (lin3e229_hit.hitValue up xC (Z.of_N fee)).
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
 assert (Row:lin3xb1_mid.midRowC d0 (lin3e570_row.rowIn d0 r0 CR) (lin3e594_prefix.saved d0 r0 CR (S (S (DL+2)))) (lin3e525_tick.sixGap up) fee word).
 { split;[exact Scan|]. split;[rewrite W1;exact Fu|]. rewrite <-Ou. exact (conj edge_route (lin3xf3_root.third_gap n m K Lim)). }
 pose proof (lin3xb1_mid.mid_walkC d0 _ _ _ _ _ [] U w T1 Row) as Up. cbv zeta in Up. rewrite LP,XE in Up. change (dP d0) with up in Up,RL,LP. rewrite edge_sent in Act2. specialize (Up Act2).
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
End lin3yb1_edge1.
