From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e556_head lin3e551_gap lin3e595_mass lin3e551_stamp lin3e551_read lin3e558_pass lin3e525_tick lin3e544_write lin3e578_head lin3e614_lift lin3e578_gap lin3e223_place lin3e540_touch lin3e544_head lin3e546_gate lin3e549_bounds lin3e615_edit lin3e617_path lin3e615_parent.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma call_rest ka u rs G g gf t w :
 7<=ka -> rootCall ka u (lvOf (upperP ka) (rs,G,Some g,Some gf)::t) ->
 rootLimit ka (callDate u) ->
 resumeAt ka (S u)
   (lvOf (upperP ka) (afterCarry (upperP ka) (atDate ka (callDate u)) rs g)::w).
Proof.
 intros K0 T L. assert (K:6<=ka) by lia.
 pose proof (regular_call_gate _ _ _ K0 T L) as A.
 unfold rootGate in A. rewrite <-(proj1 (call_fields _ _ _ T)) in A.
 rewrite visible_row in A. destruct A as (E & B & i & h & k & Pay). subst G.
 pose proof (proj1 T) as R.
 pose proof (proj1 (root_exit _ _ _ _ _ _ _ K R)) as H.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as (M & F).
 rewrite <-H in Pay.
 split.
 - replace (launch (S u)) with (S (callDate u)) by (unfold callDate,launch;lia).
   exact (write_drop ka (callDate u) rs _ g (Some gf) t _ 0%N w K R (proj2 (budget_solid _ _ _ (M i h k)))).
 - split;[exact (carry_stock _ _ _ _ _ w Pay)|].
   apply (gap_call ka u _ _ K T). exact (sent_full _ _ _ _ _ _ _ _ K R (proj1 (proj2 (proj1 Pay)))).
Qed.
Lemma paid_callers ds P f z C g j w v :
 callers ds P f z C g j w -> w<>[] ->
 z<>[] /\ callers ds P f (paidRows v z) C g j (paidRows v w).
Proof.
 intro H. induction H as [|d r xs z t C g j w D A B IH];intro N.
 - split;[exact N|constructor].
 - destruct (IH N) as [V E]. split.
   + destruct A as ((((rs & G & a & b & s & -> & _) & _) & _) & _). discriminate.
   + exact (oneCaller _ _ _ _ _ _ _ _ _ D (paid_parent _ _ _ _ _ _ A V) E).
Qed.
