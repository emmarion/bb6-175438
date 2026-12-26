From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e96_ind lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e197_bounds lin3e197_span lin3e91_chain lin3e197_guard lin3e91_sweep lin3e206_toll.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem reserve_death m P c :
 swForm (SwO P 1 c) -> credit m<=Z.of_N (aO 1 c) ->
 exists gd, swCfg m (SwO P 1 c) -[tm]->+
   DthAt (S m) (Fb1R (S m)) false gd (farS (FarO P)) /\
   Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m) /\
   forall k, (k<=4)%nat -> let ka:=(S (S m)+2)%nat in
   toll (P0K ka) (left_gap ka 0 k)<=Z.of_nat gd.
Proof.
 intros (A & B & C) D.
 pose proof (sweepO_pinch m P 1 c A B C) as T.
 assert (J:thrD m<=Z.of_N (aO 1 c)).
 { unfold credit in D. rewrite p4_Lp in D. lia. }
 destruct (Fin_farS (FarO P) A) as (X & HX & EX).
 destruct (Nat.even m) eqn:Em.
 - destruct (pinch_death_e m _ 0 X J HX Em) as (gd & Eg & R).
   rewrite <- EX in R. rewrite <- (DthAt_Er (S m) _ gd (farS (FarO P)) (evS_f m Em)) in R.
   exists gd. split;[eapply progress_trans;[exact T|exact R]|].
   split;[exact (eq_trans Eg (regular_gap m _ J))|].
   intros k K. exact (credit_pay _ _ _ _ K D Eg).
 - assert (Ho:Nat.odd m=true) by (unfold Nat.odd;now rewrite Em).
   destruct (pinch_death_o m _ 0 X J HX Ho) as (gd & Eg & R).
   rewrite <- EX in R. rewrite <- (DthAt_Or (S m) _ gd (farS (FarO P)) (evS_t m Em)) in R.
   exists gd. split;[eapply progress_trans;[exact T|exact R]|].
   split;[exact (eq_trans Eg (regular_gap m _ J))|].
   intros k K. exact (credit_pay _ _ _ _ K D Eg).
Qed.
