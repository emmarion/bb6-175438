From L3 Require lin3e41_tow lin3e437_six lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e570_block lin3e570_row lin3e573_order lin3e596_link lin3e650_second lin3e653_start lin3e695_low lin3e772_index lin3e774_inside lin3e774_residue lin3e786_good lin3e786_switch.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e570_row lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e437_six lin3e554_source lin3e650_second lin3e653_start lin3e695_low.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e550_first lin3e565_seed lin3e565_tail lin3e570_block lin3e596_link lin3e774_inside.
Local Open Scope nat_scope.
Local Opaque initialUpper rowPrice.
From L3 Require Import lin3e772_index lin3e774_residue lin3e786_switch lin3e786_good.
Local Open Scope nat_scope.
Local Opaque secondToll.
Lemma phase_two x :
 9<=x -> (x mod 4=2 <-> x=S (thirdDate (thirdLength x))).
Proof.
 intro H. unfold thirdDate,thirdLength.
 pose proof (Nat.div_mod (x-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)).
 pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.mod_upper_bound x 4 ltac:(lia)). lia.
Qed.
Definition secondOK k :=
 let x:=horizonX k in let P:=dP (secondD k) in
 let y:=rowPrice (secondD k) (initialUpper k) x in
 (secondToll k || (x mod 2 =? 1) ||
  ((x mod 4 =? 2) && (15*chargeAt P y <=? 352*scale P)%Z))%bool.
Lemma second_train k :
 let d:=secondD k in let r:=initialUpper k in
 let x:=horizonX k in let y:=rowPrice d r x in
 7<=k -> (trainPrice d y <-> (15*chargeAt (dP d) y<=352*scale (dP d))%Z).
Proof.
 intros d r x y K. split;[intros (_ & H & _);exact H|intro B].
 pose proof (computed_second k K) as X. fold x in X.
 destruct (proj1 (second_loss k x K X)) as (D & Pos & L & _ & _).
 split.
 - pose proof (proj1 (price_bounds _ _ _ (regular_paid3 k x 0 ltac:(lia) X L))) as Nonneg.
   exact (Z.le_trans _ _ _ Nonneg (row_order d r 0 x D Pos ltac:(lia))).
 - split;[exact B|].
   exact (second_good k y ltac:(lia) (second_marks k x K X x (x/2) (le_n _) (le_n _))).
Qed.
Theorem second_decides k : 7<=k -> (secondOK k=true <-> secondTest k).
Proof.
 intro K. pose proof (proj1 (proj2 (second_before_root k _ ltac:(lia) (computed_second k K)))) as L.
 unfold secondOK,secondTest. cbv zeta.
 rewrite !Bool.orb_true_iff,Bool.andb_true_iff,!Nat.eqb_eq,Z.leb_le.
 rewrite (phase_two (horizonX k) ltac:(lia)).
 rewrite <-(second_train k K).
 destruct (secondToll k);intuition congruence.
Qed.
