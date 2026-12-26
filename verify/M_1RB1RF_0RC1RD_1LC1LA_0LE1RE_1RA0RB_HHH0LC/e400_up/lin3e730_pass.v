From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e38_lvl lin3e41_tow lin3e437_six lin3e548_cut lin3e554_source lin3e650_second lin3e653_start lin3e658_lower lin3e659_bound lin3e664_prefix lin3e664_solid lin3e665_early lin3e668_law lin3e668_wrap lin3e676_late lin3e695_edge lin3e695_line lin3e695_low lin3e695_turn lin3e716_iter lin3e716_rear lin3e716_turn lin3e720_land lin3e720_second lin3e729_inner lin3e729_slots lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound lin3e664_solid lin3e664_prefix lin3e695_turn.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e716_iter lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e668_wrap lin3e650_second lin3e653_start lin3e658_lower lin3e665_early lin3e676_late lin3e695_edge lin3e695_line lin3e695_low.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
From L3 Require Import lin3e38_lvl lin3e720_land.
Local Open Scope nat_scope.
Local Opaque horizonX finalCall rearAfter.
From L3 Require Import lin3e720_second lin3e729_slots lin3e729_inner.
Local Open Scope nat_scope.
Definition rowBase k R := oldSlots (secondD k) (initialUpper k) (horizonX k) R.
Definition withBase n C B c :=
 let k:=level n in let m:=finalCall C in let d:=secondD k in let r:=initialUpper k in
 exists R w,landed n C R w c /\ startTwo k B /\
   intact d r (S m) (wideMarker d r m) /\ runsZ (dP d) w R=secondTail k C B.
From L3 Require Import lin3e695_turn.
Local Open Scope nat_scope.
Local Transparent rearAfter.
Theorem second_base n C R c :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 let m:=finalCall C in let x:=horizonX k in
 7<=k -> lin3e548_cut.firstOver k C ->
 beforeTwo n R c -> firstTest d r 1 (S m) x ->
 exists dst,c -[tm]->+ dst /\ withBase n C (rowBase k R) dst.
Proof.
 intros k d r m x K F (z & Start & Row) Pay.
 destruct (final_bounds k C K F) as [J L]. fold m x in J,L.
 pose proof (computed_second k K) as X.
 destruct (proj1 (second_loss k x K X)) as (Lv & Pos & _ & (Low & _) & _).
 assert (V:viable d r) by exact (conj Lv (conj (regPL k 2 ltac:(lia)) (conj Pos Low))).
 pose proof (proj1 (proj2 (extend_second k x K X))) as A.
 pose proof (proj2 (first_iff d r x V A) (Pay (le_n_S _ _ J))) as Fit.
 pose proof (Nat.Div0.mul_div_le x 2) as Half.
 pose proof (keep_later d r x (x/2) 1 V eq_refl A (later_second k x K X) ltac:(lia)
   Fit (forced_fit _ _ _ A Fit) (second_marks k x K X)) as Ready.
 set (B:=rowBase k R).
 assert (Base:startTwo k B) by exact (slot_start k R z [] Row).
 assert (Old:kept d r x (x/2) R z B) by exact (keep_slots d r x R z [] Row).
 assert (Begin:extended n m C R x z c).
 { unfold extended. rewrite (proj2 (Nat.leb_le _ _) J). exact Start. }
 set (t:=m-x). assert (E:x+t=m) by (unfold t;lia).
 destruct (run_kept (extended n m C) d r x (x/2) R z c B (S m) t
   (extended_split n m C) (extended_walk n m C K F L) V A (second_lined k K) Ready Begin Old ltac:(lia))
   as (Y & v & mid & Run & H & I).
 destruct (Ready t) as (M & G & U & Digit & Land).
 rewrite E in M,G,U,Digit,Land,H,I.
 destruct (turn_kept _ _ _ _ _ _ _ V A (second_lined k K) Land I M G U Digit)
   as (W & pre & T & post & Eq & Act & S0 & Out).
 pose proof (extended_split n m C Y m v mid W pre H Eq) as Enter.
 unfold extended in Enter. rewrite Nat.leb_refl in Enter.
 destruct (last_walk n C W pre mid post T K F Enter Act) as (dst & Path & End).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|].
 exists T,post. split;[exact End|]. split;[exact Base|]. split;[exact S0|].
 unfold secondTail. fold k d r m x t. cbn [rearAfter]. rewrite E. exact Out.
Qed.
