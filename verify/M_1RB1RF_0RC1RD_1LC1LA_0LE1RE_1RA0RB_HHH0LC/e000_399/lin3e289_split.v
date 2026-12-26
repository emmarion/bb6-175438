From L3 Require lin3e263_rule lin3e283_age lin3e283_test lin3e285_group lin3e285_index.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e263_rule lin3e283_age lin3e283_test lin3e285_index lin3e285_group.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e258_forecast.forecast lin3e259_origin.recover history.
Lemma history_any d f ds e z Q F top q :
 ready_date z Q ->
 history q (d::f::ds) e z Q F top=
 history (q/4) (f::ds) e (over z) (age z Q) (pass_up d z Q F) top.
Proof.
 intro L. rewrite (Nat.div_mod q 4 ltac:(lia)) at 1.
 rewrite skip_history by (destruct L;try lia;apply Nat.mod_upper_bound;lia).
 exact (visit_history _ _ _ _ _ _ _ _ _ L).
Qed.
Theorem split_any q d f ds e z Q F top :
 ready_date z Q ->
 (payable_at q (d::f::ds) e z Q F top <->
 lower_cost q d z Q F /\
 payable_at (q/4) (f::ds) e (over z) (age z Q) (pass_up d z Q F) top).
Proof.
 intro L. pose proof (Nat.div_mod q 4 ltac:(lia)). pose proof (Nat.mod_upper_bound q 4 ltac:(lia)). split.
 - intro C. split;intros i I0.
   + exact (proj1 (C i I0)).
   + exact (proj2 (proj1 (fourth_at d f ds e z Q F top i L) (C (4*i+3) ltac:(lia)))).
 - intros [C U] i I0.
   pose proof (Nat.div_mod i 4 ltac:(lia)) as M.
   pose proof (Nat.mod_upper_bound i 4 ltac:(lia)) as B.
   destruct (Nat.eq_dec (i mod 4) 3) as [E|E].
   + assert (G:i=4*(i/4)+3) by lia. rewrite G.
     apply (proj2 (fourth_at d f ds e z Q F top (i/4) L)).
     split;[apply C|apply U];[lia|apply Nat.div_le_lower_bound;lia].
   + assert (A:fullAt (Q+i)=false).
     { unfold fullAt. rewrite M at 1. rewrite clock_position by (destruct L;lia).
       apply Nat.eqb_neq. exact E. }
     cbn [canPay]. rewrite A. exact (conj (C i I0) I).
Qed.
