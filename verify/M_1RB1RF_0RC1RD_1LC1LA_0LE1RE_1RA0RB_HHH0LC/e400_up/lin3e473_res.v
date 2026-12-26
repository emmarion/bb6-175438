From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e89_arr lin3e356_width lin3e115_entry lin3e362_place lin3e362_room lin3e360_head lin3e364_credit lin3e364_value lin3e220_merge lin3e220_choice lin3e222_guard lin3e364_low lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition predictor ka a :=
 ((billM ka (i8K ka a) 3 mod 16777216) + (price10 ka a mod 16777216)
  - (fixed ka 4 a mod 16777216) - (Z.of_nat (pair_width ka 4) mod 16777216)
  - 9*Z.of_nat (PK ka)-7+109*1118481) mod 16777216.
Lemma cancel_low y b p f w q k :
 15*y=15*(b+p-f-w-9*q-7)-109+16777216*k ->
 y mod 16777216=((b mod 16777216)+(p mod 16777216)-(f mod 16777216)
   -(w mod 16777216)-9*q-7+109*1118481) mod 16777216.
Proof.
 intro E.
 pose proof (Z.div_mod b 16777216 ltac:(lia)).
 pose proof (Z.div_mod p 16777216 ltac:(lia)).
 pose proof (Z.div_mod f 16777216 ltac:(lia)).
 pose proof (Z.div_mod w 16777216 ltac:(lia)).
 assert (D:y=b+p-f-w-9*q-7+109*1118481+
  (y-(b+p-f-w-9*q-7)-1118481*k)*16777216) by lia.
 rewrite D at 1. rewrite Z.mod_add by lia.
 replace (b+p-f-w-9*q-7+109*1118481) with
   ((b mod 16777216)+(p mod 16777216)-(f mod 16777216)-(w mod 16777216)
    -9*q-7+109*1118481+(b/16777216+p/16777216-f/16777216-w/16777216)*16777216) by lia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Theorem predict_child ka a c g :
 (3<=ka)%nat -> (5<=i0K ka)%nat ->
 birth_cost (P0K ka) c -> Z.of_nat g=creditA ka 4 a c ->
 (4100<=rear10 ka a g)%nat ->
 childTest ka (i8K ka a) 3 (rear10 ka a g) mod 16777216=predictor ka a.
Proof.
 intros K J B G W. rewrite (credit_closed ka 4 a c K J B) in G.
 assert (P:(12<=P0K ka)%nat) by (pose proof (PZ ka K);pose proof (lZ ka K);lia).
 assert (Q:(12<=PK ka)%nat) by (unfold PK;lia).
 destruct (scale_term _ (KzK ka a-atV ka 4) P) as (k & H).
 rewrite <-Z.mul_assoc,H in G.
 pose proof (train_ledger (PK ka) g ltac:(lia) (kap_K ka K)) as T. cbv zeta in T.
 match type of T with context [p4 _*?z] =>
   destruct (scale_term _ z Q) as (j & A); rewrite A in T end.
 pose proof (child_short ka (i8K ka a) 3 (rear10 ka a g) K) as V.
 unfold signedM in V. unfold rear10 in W,V |- *.
 unfold predictor. apply (cancel_low _ _ _ _ _ _ (-j-15*32*k)). lia.
Qed.
