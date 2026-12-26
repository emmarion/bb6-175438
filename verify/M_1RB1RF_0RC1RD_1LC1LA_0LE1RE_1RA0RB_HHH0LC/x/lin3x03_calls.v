From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e255_tick lin3e34_tr lin3e368_origin lin3e41_tow lin3e525_tick lin3e565_seed lin3e636_ports lin3e661_stack lin3e666_tail lin3e672_lean lin3e674_clock lin3h05_origin lin3h07_all lin3h07_free lin3h07_young lin3h10_route lin3h13_zone lin3h14_open lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_plan lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h17_prefix lin3h18_cycle lin3h18_touch lin3h20_cycle lin3h32_touch lin3h36_gate lin3h39_touch lin3h40_route lin3h67_far lin3h81_walk lin3h89_step lin3i36_line lin3i36_visit lin3r_rules lin3x03_u_h18_call lin3x03_u_h81_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3h07_free lin3h10_route lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3h14_open.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e525_tick lin3h13_zone lin3h15_e505_step lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h17_prefix lin3h18_touch lin3h18_cycle lin3h20_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h32_touch lin3h36_gate lin3h39_touch lin3h40_route.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Open Scope nat_scope.
Local Notation freeAtT := lin3h07_young.freeAtT.
Section Visit.
Variables (n:nat) (QM:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<=QM -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=QM -> lin3h05_origin.roomAtO true n Q.
Lemma root_payU (FbN:N) (R:list run) (D:nat) (w:list lev) (x:Z) (c:Q*tape) :
 2<=D -> ka<=8*D+11 -> 2*D+3<=QM -> @rowReady true ka D (rfd (D-2)) ->
 callAmount ka D (rfd (D-2))=x -> freeAtT n FbN R (2*D+3) (rowAt ka D w) c ->
 exists z, lin3h05_origin.freeAtO true n FbN R (2*D+3) z c /\
  lin3e661_stack.repaid 1 up (@due true ka (2*D+3)) z (Pnx up) x w [paidRoot D].
Proof.
 intros D1 HA HW3 Y EA Free.
 pose proof Y as (Ri0 & Or & _).
 assert (SD:ka+7<=@lin3h16_e511_scale.spanT true D) by (change (@lin3h16_e511_scale.spanT true D) with (18+8*D);clear - D1 HA;lia).
 destruct (@lin3x03_u_h18_call.call_row true ka D _ ltac:(clear - K;lia) SD I
   (Lim (2*D+3) HW3) Ri0 Or) as (h & F1).
 pose proof (lin3h36_gate.full_wide _ _ _ _ _ F1) as W1.
 pose proof (lin3h39_touch.forecast_furtherG _ _ _ (lin3e525_tick.sixGap up) _ _ W1) as C1.
 change (dP (lin3e255_tick.root ka h h 3)) with up in C1.
 rewrite (lin3h32_touch.root_amount ka D (rfd (D-2)) ltac:(clear - K;lia)) in C1.
 pose proof (lin3h40_route.full_route _ _ _ _ _ W1) as R1.
 rewrite EA in C1. clear W1 F1.
 unfold rowAt,lin3h15_e505_step.line in Free. rewrite (@lin3h16_e512_turn.last_shape true) in Free. cbn [lin3h15_e505_step.frame] in Free.
 pose proof (lin3h89_step.pay_one (lin3e255_tick.root ka h h 3) _ _ _ _ w x R1 C1) as Pd.
 clear R1 C1.
 change (dP (lin3e255_tick.root ka h h 3)) with up in Pd.
 rewrite <-lin3h07_all.free_true in Free.
 eexists. exact (conj Free Pd).
Qed.
Theorem root_carryU (FbN:N) (R T B:list run) (D:nat) (w pre post:list lev) (x:Z) (c:Q*tape) :
 2<=D -> ka<=8*D+11 -> 2*D+3<=QM -> @rowReady true ka D (rfd (D-2)) ->
 callAmount ka D (rfd (D-2))=x ->
 lin3e20_zone.runsZ (Pnx up) w R=lin3e20_zone.runsZ (Pnx up) pre B ->
 lin3e672_lean.walks (Pnx up) x pre B post T ->
 freeAtT n FbN R (2*D+3) (rowAt ka D w) c ->
 exists (dst:Q*tape), c -[tm]->+ dst /\ freeAtT n FbN T (S (2*D+3)) (paidRoot D::post) dst.
Proof.
 intros D1 HA HW3 Y EA Sp Wk Free.
 destruct (root_payU FbN R D w x c D1 HA HW3 Y EA Free) as (z & Fr0 & Pd).
 rewrite (@lin3h15_e525_plan.amount_at true) in Pd.
 destruct (lin3h81_walk.walk_paidO true n FbN (2*D+3) 1 _ R c (Pnx up) _ _ _ pre post B T
   ltac:(intros _;change (lin3e368_origin.origin true) with 1;clear;lia)
   (Room (2*D+3) HW3) Fr0 Pd Sp Wk)
   as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr. cbn [app] in Fr. rewrite <-(@lin3h15_e525_plan.amount_at true) in Fr.
 exists dst. exact (conj Run Fr).
Qed.
Theorem root_billsU (FbN:N) (T:list run) (D:nat) (post:list lev) (c:Q*tape) :
 2<=D -> ka<=8*D+11 -> 2*D+7<=QM -> @rowReady true ka D (rfd (D-2)) ->
 freeAtT n FbN T (S (2*D+3)) (paidRoot D::post) c ->
 exists (dst:Q*tape), c -[tm]->* dst /\ freeAtT n FbN T (2*(D+2)+3) (rowAt ka (D+2) post) dst /\
  @rowReady true ka (D+2) (rfd D).
Proof.
 intros D1 HA HW Y Fr.
 assert (SD:ka+7<=@lin3h16_e511_scale.spanT true D) by (change (@lin3h16_e511_scale.spanT true D) with (18+8*D);clear - D1 HA;lia).
 destruct (@lin3x03_u_h81_tick.split_rise true ka D _ post
   ltac:(clear - K;lia) I SD (Lim (2*D+7) HW) Y) as (Up & Bl & Y').
 rewrite (@lin3h16_e512_turn.last_shape true) in Up. cbv beta iota in Up.
 match type of Up with _ = ?z1 =>
   assert (Fr2:freeAtT n FbN T (2*(D+2)) z1 c) end.
 { rewrite <-Up. replace (2*(D+2)) with (S (2*D+3)) by (clear;lia). exact Fr. }
 clear Fr Up.
 pose proof (lin3h17_prefix.bills_testsF ka 3 (2*(D+2)) _ _ true 0 0 Bl) as T1.
 pose proof (lin3h13_zone.tests_route _ _ _ _ _ _ _ _ _ _ _ _ T1) as T2. clear T1 Bl.
 rewrite <-lin3h07_all.free_true in Fr2.
 destruct (lin3h07_free.free_actionsF true n FbN T (fun J=>lineT ka J) (2*(D+2)) 3 true 0 _ true _ c (lin3h10_route.lineT_point n)
   ltac:(change (lin3e368_origin.origin true) with 1;clear;lia) (Room (2*(D+2)+3-1) ltac:(clear - HW;lia))
   (lin3h67_far.still_actions _ _ _ _ _ _ _ _ _ true 0 T2) Fr2) as (dst2 & Run2 & Far2).
 rewrite lin3h07_all.free_true in Far2.
 exists dst2. split;[exact Run2|]. split;[|exact Y'].
 unfold rowAt. replace (D+2-2) with D by (clear;lia).
 replace (2*(D+2)+3) with (2*D+7) by (clear;lia). replace (2*(D+2)+3) with (2*D+7) in Far2 by (clear;lia). exact Far2.
Qed.
Variable U0 : nat.
Hypothesis HL : ka<=16*U0+43.
Definition callW (FbN:N) : lin3e636_ports.visitState := fun R u z c => U0<=u /\ lin3i36_line.callV n FbN R u z c.
Lemma call_flexibleW (FbN:N) : lin3e666_tail.flexible (Pnx up) (callW FbN).
Proof. intros R j z c T w [L H] E. split;[exact L|]. exact (lin3i36_line.call_flexible n FbN _ _ _ _ _ _ H E). Qed.
Theorem call_walkingU (FbN:N) (M:nat) : 4*M+11<=QM ->
 lin3e674_clock.walkingVisits (Pnx up) (lin3i36_line.callG n) M (callW FbN).
Proof.
 intros HM R j t c v Tail Hj [HU [Far Y]] Wk.
 destruct (root_carryU FbN R Tail R (2*j+4) t t v ((lin3i36_line.callG n) j) c ltac:(clear;lia) ltac:(clear - HU HL;lia) ltac:(clear - HM Hj;lia)
   Y eq_refl eq_refl Wk Far) as (mid & Run & Fr).
 destruct (root_billsU FbN Tail (2*j+4) v mid ltac:(clear;lia) ltac:(clear - HU HL;lia) ltac:(clear - HM Hj;lia) Y Fr)
   as (dst & Run2 & Far2 & Y2).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run Run2)|].
 split;[clear - HU;lia|]. unfold lin3i36_line.callV. replace (2*S j+4) with (2*j+4+2) by (clear;lia).
 replace (2*j+4+2-2) with (2*j+4) by (clear;lia). exact (conj Far2 Y2).
Qed.
Theorem call_visitsU (FbN:N) (M:nat) : 4*M+11<=QM ->
 lin3i36_visit.visitsV (Pnx up) (lin3i36_line.callG n) M (callW FbN).
Proof. intro HM. exact (lin3i36_visit.walking_visits _ _ _ _ (call_flexibleW FbN) (call_walkingU FbN M HM)). Qed.
End Visit.
Lemma stack_mono l : forall (A B:lin3e636_ports.visitState), (forall R u z c,A R u z c -> B R u z c) ->
 forall R h t c,lin3i36_visit.stackV A l R h t c -> lin3i36_visit.stackV B l R h t c.
Proof.
 induction l as [|[d r] l IH];intros A B H R h t c S0;[exact (H _ _ _ _ S0)|].
 cbn [lin3i36_visit.stackV] in *. revert S0. apply IH. intros R1 u z c1 (y & O & X). exists y. exact (conj O (H _ _ _ _ X)).
Qed.
Lemma stack_from (U0:nat) l : forall (A:lin3e636_ports.visitState) R h t c, U0<=h ->
 lin3i36_visit.stackV A l R h t c -> lin3i36_visit.stackV (fun R u z c=>U0<=u /\ A R u z c) l R h t c.
Proof.
 induction l as [|[d r] l IH];intros A R h t c L H;[exact (conj L H)|].
 cbn [lin3i36_visit.stackV] in *. pose proof (IH _ _ _ _ _ L H) as X. revert X. apply stack_mono.
 intros R1 u z c1 (Lu & y & O & Y). exists y. split;[exact O|]. split;[|exact Y].
 unfold lin3e565_seed.thirdDate. clear - Lu. lia.
Qed.
