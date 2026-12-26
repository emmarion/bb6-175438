(* lin3xy2_low (stage lin3xy2), written by work/lin3xy2/gen_low.py from lin3xf3_root.third_refusal and lin3yb1_step2.third_restG: THE LOW ROOT (cut remainder 3, first date unpaid and low) AS A ROOT LAW OVER MAPS.
   The root visits row two once more: M before that visit, M1 after it.  No level, no step bound. *)
From L3 Require lin3ex6_open lin3ex6_mid lin3ex6_tie lin3x21_open.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e15_ucls lin3e20_zone lin3e221_loop lin3e223_place lin3e230_cost lin3e257_budget lin3e257_div lin3e257_measured lin3e259_index lin3e267_class lin3e288_reserve lin3e34_tr lin3e41_fin lin3e41_tow lin3e505_clock lin3e512_turn lin3e514_deficit lin3e525_tick lin3e549_bounds lin3e557_fields lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_head lin3e664_solid lin3e669_align lin3e672_lean lin3e716_iter lin3e716_rear lin3e729_slots lin3e772_bounds lin3e93_sweep lin3f27_fold lin3f27_link lin3h05_origin lin3h07_all lin3h07_young lin3h15_e504_class lin3h15_e504_hist lin3h15_e505_clock lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_plan lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_range lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h48_s7 lin3h51_adm lin3h68_root lin3h70_root lin3h81_after lin3h90_root lin3h92_meter lin3h92_walk lin3i38_root lin3r_rules lin3v12_mid lin3w09_root lin3x03_budget lin3x03_mid lin3x03_quiet lin3x03_root lin3x03_site lin3x08_ready lin3x08_root lin3x93_return lin3x98_route lin3xb1_mid lin3xb1_scan lin3xf3_amount.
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
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route.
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
Local Notation firstL := lin3h48_s7.firstL.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation farT := lin3h81_after.farT.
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
From L3 Require Import lin3b2_rle lin3xf3_root.
From L3 Require lin3e259_index lin3ya7_step lin3ya7_third lin3ya7_roots lin3ya7_exit lin3xy2_step lin3xf3_guard lin3xs6_z_xf3_guard lin3x08_ready lin3e725_tag lin3i42_link lin3e729_slots lin3xs6_z_v13_link.
Definition visitedMap (P:nat) (x:Z) (M M1:list run->list run) : Prop := forall X,exists w T,walks P x [] (M X) w T /\ runsZ P w T=M1 X.
Theorem third_refusalM n m (M M1:list run->list run) : 7<=level n -> level n<=16*m+43 -> thirdRootAt n m ->
 (forall Q,Q<lin3x03_mid.cutDate m 3 -> lin3h05_origin.roomAtO true n Q) ->
 visitedMap (Pnx (upperP (level n))) (lin3e570_row.rowIn (lin3e41_fin.d3K (level n) 0 0 0) (@lin3h22_values.amountAt true (level n) 0) (S m)) M M1 ->
 forall (FbN:N) X (c:Q*tape), lin3w09_root.callEnd n m FbN [] (M X) c -> exists dst,c -[tm]->* dst /\ lin3x03_root.atRefusalV n (S (lin3x03_mid.cutDate m 3)) (thirdRow n m) FbN [] (M1 X) dst.
Proof.
 intros K HD At3 Room Vis FbN X c (T1 & post1 & Fr & Y & W2). pose proof At3 as (Lim & Over & Price & Rt & Late).
 destruct (lin3x03_root.root_quietC n m 3 ltac:(clear;lia) HD K Lim Room FbN T1 post1 c Y Fr) as (c1 & R1 & (Far & O & Fu & _)).
 rewrite (third_row n m) in Far,O,Fu.
 destruct (Vis X) as (w & T2 & Act & End).
 pose proof (lin3xf3_amount.over_amountL (level n) 0 0 0 (S m) K ltac:(apply Lim;unfold lin3x03_mid.cutDate;clear;lia)) as Amt.
 replace (2*S m+4) with (2*m+4+2) in Amt by (clear;lia). replace (2*m+4+2-2) with (2*m+4) in Amt by (clear;lia).
 rewrite <-Amt in Act.
 destruct (third_step n m K HD Lim Over Price Rt Late FbN T1 post1 c1 _ T2 w Far Fu W2 Act) as (c2 & R2 & F2 & S2).
 assert (O2:lin3e505_clock.ordinary (S (lin3x03_mid.cutDate m 3)) (thirdRow n m)).
 { pose proof (@lin3h15_e505_clock.next_ordinary true (level n) _ _ O) as N. rewrite (@lin3h17_e512_turn.restart_fields true) in N. exact N. }
 destruct (lin3x08_root.ready_refusal n (S (lin3x03_mid.cutDate m 3)) (thirdRow n m) K (third_root_ready n m K At3) FbN T2 w c2 [] (M1 X) ltac:(clear;lia) O2 S2 F2 End) as (dst & R3 & At).
 exists dst. split;[|exact At].
 exact (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ R2 R3))).
Qed.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation FE := lin3f27_link.FE.
Theorem low_lawM N m L (M M1:list run->list run) : let C:=lin3x03_mid.cutDate m 3 in 7<=level N -> level N<=16*m+43 -> 2*(8*level N+64)<=C -> S C<=L ->
 (lin3e573_order.valueAt (d0 N) (r0 N) L 0<=lin3e9_unit.AP (upperP (level N)))%Z -> lin3ya7_third.lowThird N m -> (forall Q,Q<C -> lin3h05_origin.roomAtO true N Q) ->
 visitedMap (Pnx (upperP (level N))) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S m)) M M1 ->
 lin3xy2_step.rootLawM N m (S C) (lin3e259_index.markerAt 2 (S C)) (lin3e729_slots.slotRuns (upperP (level N)) (thirdRow N m)) (FE,3) M M1.
Proof.
 intros C K7 HD Big Late Zero (Th & Wide) Room Vis. pose proof Th as (Lim & Over & Price & _ & LateC). pose proof Price as (Odd & _ & Cap).
 pose proof (lin3x08_ready.ready_after N C K7 (conj Lim Over) Odd LateC) as Rd.
 assert (EC:2*(2*m+4+2)+3=C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Sl:lin3i42_link.botOKG (dP (d0 N)) (FE,3) (thirdRow N m) /\ lin3xs6_z_x07_lend.frontV (thirdRow N m)=(FE,3)).
 { apply (lin3xf3_guard.third_slot N m K7);rewrite EC;[exact Lim|exact Wide]. }
 pose proof (lin3xs6_z_xf3_guard.root_layers N C L K7 Rd Odd Cap Late Zero Big) as Ly.
 split;[exact Rd|]. split;[exact (lin3ya7_roots.marker_near (S C))|]. split;[exact (lin3ya7_roots.tags_layers N (S C) L _ Late Ly)|]. split.
 - intros FbN X c H. exact (third_refusalM N m M M1 K7 HD Th Room Vis FbN X c H).
 - pose proof (lin3ya7_step.foot_slot N (S C) (lin3e259_index.markerAt 2 (S C)) (thirdRow N m) (lin3ya7_roots.marker_near (S C)) (proj1 Sl)) as F.
   pose proof (proj2 Sl) as E. unfold lin3xs6_z_x07_lend.frontV in E. rewrite E in F. exact F.
Qed.
