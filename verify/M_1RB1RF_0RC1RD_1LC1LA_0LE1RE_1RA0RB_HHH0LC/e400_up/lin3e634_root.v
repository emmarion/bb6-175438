From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e255_tick lin3e514_deficit lin3e525_tick lin3e540_touch lin3e546_gate lin3e549_bounds lin3e551_call lin3e551_path lin3e551_read lin3e555_age lin3e556_head lin3e558_root lin3e578_head lin3e583_call lin3e595_mass lin3e634_pass lin3e42_fast.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem marker_root ka u z C a y w :
 7<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 marked (upstairs ka) (ageBase ka u) (List.tl z) C a y w ->
 exists v,marked (upperP ka) (atDate ka (callDate u)) z C a y v /\ List.tl v=w.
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
 rewrite <-H in Pay.
 unfold onCall,sight in V. rewrite visible_row in V.
 destruct (marker_transfer (root ka i h k) (atDate ka (callDate u)) rs _ g gf C a y t w (regA_PL ka 1 ltac:(lia))
   (conj (M i h k) (conj F (eq_trans H (root_out ka (callDate u) i h k (length rs))))) eq_refl B
   (proj1 (prior_pay _ _ _ _ Pay)) (proj1 (proj2 (prior_pay _ _ _ _ Pay))) ltac:(
 change (marked (upstairs ka)
    (further (upperP ka) (lastPaid (upperP ka) (atDate ka (callDate u)) rs) g gf) t C a y w);
 rewrite H;exact V)) as (v & m & Mark & _ & _ & Id & _).
 exists v. exact (conj Mark Id).
Qed.
