From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3e108_end lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e288_reserve lin3e38_sz lin3e41_tow lin3e42_fast lin3e525_tick lin3e573_order lin3e664_solid lin3e716_rear lin3e766_lean lin3e766_turn lin3e93_sweep lin3e9_unit lin3f27_fold lin3h05_origin lin3h15_e504_hist lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_call lin3h68_root lin3h90_root lin3h92_meter lin3r_rules lin3w09_root lin3x03_quiet lin3x03_root lin3x03_site lin3x10_root.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3b1_jump lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3e525_tick lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_call.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Definition rootPartG (n m C:nat) (B:list lin3f27_fold.rowD -> list run -> list run) : Prop :=
 forall (FbN:N) ws X (c:Q*tape),lin3w09_root.callEnd n m FbN ws X c ->
 exists dst,c -[tm]->* dst /\ lin3x10_root.atRefusalG n C (B ws X) FbN dst.
Definition leanRootAt (n m:nat) : Prop :=
 (forall Q,Q<4*m+12 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (4*m+12) /\
 lin3x10_root.leanAtRoot n (4*m+12) /\ 4*m+13<lastTurnL (level n).
Definition leanB (n m:nat) (ws:list lin3f27_fold.rowD) (X:list run) : list run :=
 lin3e766_turn.spareRear (lin3e257_measured.lowD (level n) 3)
  (lin3e573_order.valueAt (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) (4*m+12) (markerAt 2 (4*m+12)))
  (@lin3h17_e512_turn.refund true (level n) (2*m+4)) (rowsRuns ws X).
Lemma p4_pow q : lin3e93_sweep.p4 q=(4^Z.of_nat q)%Z.
Proof. unfold lin3e93_sweep.p4. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_1_l,Z.pow_mul_r by lia. reflexivity. Qed.
Lemma rich_slot P G : lin3e42_fast.RegA P -> lin3e288_reserve.rich P G ->
 (4096<=G)%N /\ (KR P+lin3e227_upper.tollL P+4<=Z.of_N G)%Z.
Proof.
 intros R H. pose proof (proj1 (proj1 R)) as P0.
 assert (P1:1<=P) by (clear - P0;lia).
 pose proof (lin3e38_sz.KR_R P (proj1 R)) as A. pose proof (lin3e108_end.KR_UKg P P1) as B.
 assert (U:lin3e108_end.UKg P=lin3e227_upper.tollL P) by exact (lin3e108_end.UKg_C P).
 pose proof (lin3e38_sz.L_A P (proj1 R)) as L. pose proof (lin3e38_sz.A_big P (proj1 R)) as Bg.
 unfold lin3e288_reserve.rich in H. rewrite p4_pow in H.
 revert A B U L Bg H. generalize (4^Z.of_nat P)%Z, (Z.of_N (LpN P)), (KR P), (lin3e108_end.UKg P), (lin3e227_upper.tollL P).
 intros a l k u t A B U L Bg H. assert (Z:(1000000*a<=a*a)%Z) by (clear - Bg;nia). split;lia.
Qed.
Theorem root_lean n m : 7<=level n -> level n<=16*m+43 -> leanRootAt n m ->
 (forall Q,Q<4*m+12 -> lin3h05_origin.roomAtO true n Q) ->
 rootPartG n m (4*m+12) (leanB n m).
Proof.
 intros K HD (Lim & Over & Pr & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 assert (Ec:4*m+12=2*(2*m+4+2)+0) by (clear;lia).
 assert (Lim2:forall Q,Q<2*(2*m+4+2)+0 -> @lin3h17_e546_gate.rootLimit true (level n) Q) by (rewrite <-Ec;exact Lim).
 assert (Room2:forall Q,Q<2*(2*m+4+2)+0 -> lin3h05_origin.roomAtO true n Q) by (rewrite <-Ec;exact Room).
 destruct (lin3x03_root.root_quietC n m 0 ltac:(clear;lia) HD K Lim2 Room2 FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 rewrite <-Ec in Far,O,So. cbn [lin3x03_quiet.quietRow] in Far,O.
 assert (Em:markerAt 2 (4*m+12)=2*m+4+2).
 { unfold lin3e259_index.markerAt. symmetry. apply (Nat.div_unique _ 2 _ 1);clear;lia. }
 assert (Ri:lin3e288_reserve.rich (upperP (level n)) (@lin3h17_e512_turn.refund true (level n) (2*m+4))).
 { apply (@lin3h18_call.refund_rich true (level n) (2*m+4) K).
   - change (@lin3h16_e511_scale.spanT true (2*m+4)) with (18+8*(2*m+4)). clear - HD. lia.
   - apply Lim. clear. lia. }
 destruct (rich_slot _ _ (lin3e42_fast.regA_PL (level n) 1 ltac:(clear - K;lia)) Ri) as [Min Rm].
 assert (F:lin3h68_root.firstOverL true (level n) (4*m+12)) by (split;[exact Lim|exact Over]).
 assert (E2:(4*m+12) mod 2=0) by (replace (4*m+12) with ((2*m+6)*2) by (clear;lia);apply Nat.Div0.mod_mul).
 destruct (lin3x10_root.lean_refusal n (4*m+12) (@lin3h17_e512_turn.refund true (level n) (2*m+4)) FbN T1 post1 c3 K E2 F Pr
   ltac:(replace (S (4*m+12)) with (4*m+13) by (clear;lia);exact Late) (lin3x03_site.date_early n (4*m+12) K Lim Over) ltac:(clear;lia)) as (dst & Run4 & At).
 - unfold lin3e664_solid.intact. rewrite lin3h90_root.bottom_writesL;[exact So|clear - K;lia|clear;lia].
 - exact Min.
 - exact Rm.
 - rewrite Em. exact Far.
 - exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|]. rewrite W2 in At. exact At.
Qed.
Lemma lean_ready n m : 7<=level n -> leanRootAt n m -> lin3x10_root.overReady n (4*m+12).
Proof.
 intros K (Lim & Over & _ & Late). apply (lin3x10_root.ready_any n (4*m+12) K);[split;[exact Lim|exact Over]|].
 replace (S (4*m+12)) with (4*m+13) by (clear;lia). exact Late.
Qed.
Lemma lean_shape n m ws X : lin3x10_root.leanAtRoot n (4*m+12) ->
 let d:=lin3e257_measured.lowD (level n) 3 in
 let x:=lin3e573_order.valueAt d (@lin3h15_e504_hist.due true (level n) 0) (4*m+12) (markerAt 2 (4*m+12)) in
 leanB n m ws X=trailRuns [lin3e525_tick.sixGap (dP d)] (lin3e766_lean.slotChild (dP d) x
  (@lin3h17_e512_turn.refund true (level n) (2*m+4)) (lin3e716_rear.fall d x) (rowsRuns ws X)).
Proof.
 intros Pr d x. unfold leanB,lin3e766_turn.spareRear. fold d. fold x.
 replace (x<=?AP (dP d))%Z with false;[reflexivity|]. symmetry. apply Z.leb_gt. exact (proj1 Pr).
Qed.
