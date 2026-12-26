From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e213_train lin3e372_entry lin3e368_opening lin3e374_dates lin3e375_size lin3e376_scalar lin3e376_carry lin3e376_guards lin3e240_guard lin3e377_exit lin3e377_guard lin3e377_bridge lin3e377_prices lin3e377_step.
Import ListNotations.
From L3 Require Import lin3e214_end lin3e213_contact lin3e239_band lin3e359_return lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma far_le q p d g :
 scales4 q p -> (2*d<3*p4 q)%Z ->
 Z.to_nat (remainingFar false q p d g)<=g.
Proof.
 intros (P & Scale) D.
 pose proof (base_range q).
 pose proof (lin3e214_end.upper q p d ltac:(lia) ltac:(unfold value;lia)) as U.
 pose proof (four_pos (p+q)). pose proof (four_pos (S (endSize false q p))).
 unfold remainingFar. cbv zeta. rewrite trainPolynomial_eq.
 unfold debtR,dvValue. unfold trainOut in U. lia.
Qed.
Theorem restart_le n l y g r c :
 branch n=false -> initialTests n -> entryOne n l y g r c ->
 let '(_,b) := restartMap n y g in b<=g.
Proof.
 intros Br Test (Price & Paid & Rt & rs & Len & Tail & Row).
 pose proof (date_four_guards _ Test) as (G & J & W).
 destruct (carry_both n (branch n) (pairsB (branch n) 2 4) (indexB (branch n) 2 4)
   (waitB (branch n) 2 4) l Rt rs y (middleSize n) c
   ltac:(intro X;rewrite X in Len;discriminate)
   ltac:(rewrite Len;lia) ltac:(rewrite Len;exact G) (middle_room n) Price J W (proj2 Test) Row)
   as (a & mid & (_ & _ & _ & _ & _ & _ & _ & Guard & _ & Size & _) & _ & U & _).
 rewrite Len in U,Size. rewrite <-U in Guard.
 pose proof (band4 (level n) _ _ ltac:(unfold level;lia) Guard Size) as (_ & U0).
 unfold restartMap,contactMap. cbv zeta.
 replace (remainingFar (branch n)) with (remainingFar false) by (rewrite Br;reflexivity).
 exact (far_le _ _ _ _ (reentry_scale n) U0).
Qed.
