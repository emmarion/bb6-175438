From L3 Require lin3e23_end.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_child.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e84_seq lin3e69_lci lin3e196_num lin3e206_toll lin3e197_dash lin3e91_chain lin3e35_kap lin3e93_sweep lin3e472_cost lin3e742_even.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma both_tA m : 3*tAS m<=5*scale m^2.
Proof.
 destruct (Nat.even m) eqn:E;[exact (upper_even m E)|].
 apply upper_tA. unfold Nat.odd. now rewrite E.
Qed.
Lemma all_credit m : credit m<=ceiling m.
Proof.
 pose proof (both_tA m) as A.
 pose proof (upper_ek (lp (seqL (S m))) (lin3e23_end.x0N (S (S m)+2))).
 pose proof (lbound (lp (seqL (S m)))). pose proof (lbound (P0K (S (S m)+2))).
 unfold credit,ceiling,thrD,cFS,LN_,wide. rewrite roomNeed_eq,p4_eq.
 unfold scale,lin3e16_child.FF in A.
 replace (Z.of_nat (2*lp (seqL m)+4+2)) with (2*Z.of_nat (lp (seqL m))+6) in A by lia.
 replace (Z.of_nat (S (2*P0K (S (S m)+2)+1))) with (2*Z.of_nat (P0K (S (S m)+2))+2) by lia.
 pose proof (Z.pow_nonneg (4^(2*Z.of_nat (lp (seqL m))+6)) 2
   (Z.pow_nonneg 4 _ ltac:(lia))). lia.
Qed.
