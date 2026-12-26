From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e255_tick lin3e514_deficit lin3e525_tick lin3e540_touch lin3e546_gate lin3e549_bounds lin3e551_call lin3e551_path lin3e551_read lin3e555_age lin3e556_head lin3e558_root lin3e578_head lin3e583_call lin3e595_mass lin3e672_lean lin3e673_carry lin3e625_root lin3e614_lift.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem walk_root ka u z Rt Tail w :
 7<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 walks (upstairs ka) (ageBase ka u) (List.tl z) Rt w Tail ->
 exists v,walks (upperP ka) (atDate ka (callDate u)) z Rt v Tail /\ List.tl v=w /\ resumeAt ka (S u) v.
Proof.
 intros K0 T L V. assert (K:6<=ka) by lia.
 pose proof (regular_call_gate _ _ _ K0 T L) as A.
 unfold rootGate in A. rewrite <-(proj1 (call_fields _ _ _ T)) in A.
 rewrite <-(regular_amount _ _ _ K T L) in V.
 pose proof (proj1 T) as R.
 pose proof R as (rs & G & a0 & f & t & Y & _). subst z.
 rewrite visible_row in A. destruct a0 as [g|],f as [gf|];try contradiction.
 destruct A as (E & B & i & h & k & Pay). subst G.
 pose proof (proj1 (root_exit _ _ _ _ _ _ _ K R)) as H.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as (M & F).
 rewrite (root_out ka (callDate u) i h k (length rs)) in Pay.
 unfold onCall,sight in V. rewrite visible_row in V.
 pose proof (parent_walk (root ka i h k) (atDate ka (callDate u)) rs _ g gf t Rt w Tail
   (conj (conj (M i h k) (conj F (eq_trans H (root_out ka (callDate u) i h k (length rs)))))
    (conj (conj eq_refl B) (conj (proj1 (prior_pay _ _ _ _ Pay)) (proj1 (proj2 (prior_pay _ _ _ _ Pay)))))) ltac:(
 change (walks (upstairs ka)
    (further (upperP ka) (lastPaid (upperP ka) (atDate ka (callDate u)) rs) g gf) t Rt w Tail);
 rewrite H;exact V)) as Mark.
 eexists. split;[exact Mark|]. split;[reflexivity|].
 exact (call_rest ka u rs _ g gf t w K0 T L).
Qed.
