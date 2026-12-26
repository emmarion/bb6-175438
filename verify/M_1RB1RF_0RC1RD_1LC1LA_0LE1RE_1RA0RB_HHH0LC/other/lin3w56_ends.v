From L3 Require lin3e437_six lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e663_drift lin3e663_rate lin3e665_early lin3e668_law lin3e675_zero lin3e695_low lin3e716_iter lin3e725_space lin3e725_tag lin3e726_cap lin3e727_after lin3e727_rewind lin3e728_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e573_order lin3e659_bound lin3e663_drift lin3e675_zero.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e437_six lin3e554_source lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e653_start lin3e665_early lin3e695_low.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque horizonX finalCall rearAfter.
From L3 Require Import lin3e663_rate lin3e725_tag lin3e725_space lin3e726_cap lin3e727_rewind lin3e727_after.
Local Open Scope nat_scope.
Theorem two_ends_at k C :
 7<=k -> horizonX k<=finalCall C -> lin3e728_guard.endsFit k C -> twoGuards k C.
Proof.
 intros K Bound (A & B & E).
 set (x:=horizonX k) in *. set (m:=finalCall C) in *.
 set (d:=secondD k) in *. set (r:=initialUpper k) in *.
 pose proof (computed_second k K) as X. destruct (second_ready k K) as [V Rap].
 destruct (reached_bar d r x (x/2-2) ltac:(lia) B) as [U L].
 assert (Fit:lin3e675_zero.fitsRow d r x (x/2)) by (left;lia).
 pose proof (Nat.Div0.mul_div_le x 2).
 pose proof (keep_later d r x (x/2) 1 V eq_refl Rap (later_second k x K X) ltac:(lia)
    Fit U (second_marks k x K X)) as Next.
 unfold twoGuards,second_guards,secondTurns. cbv zeta. fold d r x m.
 intros a J. pose proof (Next a) as Y.
 assert (Z:0<wideMarker d r (x+a)).
 { pose proof (proj1 (proj2 (proj2 Y))) as G. unfold forced in G.
   destruct (wideMarker d r (x+a));[|lia].
   pose proof (mark_order d r (x+a) 0 m 0 (proj1 V) (proj1 (proj2 (proj2 V)))
     ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)). lia. }
 split;[exact Z|]. split;[|split;[exact Y|]].
 - destruct a as [|a];cbn [savedCount];[rewrite Nat.add_0_r;lia|].
   pose proof (proj2 (next_bar d r (x+a) 1 (proj1 V) (proj1 (proj2 (proj2 V)))
     eq_refl (proj1 (proj2 (proj2 (Next a)))))) as D.
   change (retreat 1) with 73 in D. rewrite (Nat.add_succ_r x a) in Z |- *. lia.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. exact (lin3e728_guard.original_tags k K).
   + rewrite Nat.add_succ_r. exact (emitted_tags d r (x+a) (plain_second k K)).
Qed.
