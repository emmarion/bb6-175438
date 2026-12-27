From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e20_to_ex5_tie e227_to_e335_child
 e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e27_to_e38_up e318_to_e675_turn e343_to_e695_law
 e445_to_i49_final e491_to_e706_join e499_to_e512_hit e610_to_h07_all e648_to_x93_return e674_to_i47_put e678_to_e716_rear e679_to_e695_base
 e697_to_h22_four e736_to_x05_slot ex6_to_h24_blank ex6u_to_xb1_scan h92_to_x75_band i42_to_xy3_slot.
From BusyCoq Require BB62 TM.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e221_loop lin3e41_tow.
Import lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr
 lin3h15_e505_clock lin3e288_reserve lin3e505_clock lin3e525_tick lin3h15_e505_step lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate
 lin3h18_cycle.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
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
 destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K7)) as [V Rap].
 destruct (lin3e716_iter.run_kept (onReady FbN) d0 r0 C (markerAt 2 C) T _ c _ QL (QL-C) (ready_split FbN) (ready_walks FbN) V Rap
   (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K7)) Keep (conj (le_n _) Far) Old ltac:(clear - Late;lia)) as (T' & w & dst & Run & [_ At] & [I Wd]).
 replace (C+(QL-C)) with QL in At,I,Wd by (clear - Late;lia).
 assert (LC:savedCount d0 r0 C (markerAt 2 C) (QL-C)=wideMarker d0 r0 (QL-1)).
 { remember (QL-C) as j eqn:E. destruct j as [|j];[exfalso;clear - E Late;lia|].
   cbn [lin3e716_iter.savedCount]. f_equal. clear - E. lia. }
 rewrite LC in I,Wd. rewrite W0 in Wd.
 exists dst. split;[exact Run|]. exists T',w. exact (conj At (conj I Wd)).
Qed.
End Ready.

