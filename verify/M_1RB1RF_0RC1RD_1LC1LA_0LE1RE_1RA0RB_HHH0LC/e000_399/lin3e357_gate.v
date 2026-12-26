From L3 Require lin3z07_low.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e197_bounds lin3e200_gap lin3e201_law lin3e201_apply lin3e202_five lin3e202_pay lin3e106_width lin3e356_blank lin3e35_kap lin3e356_width lin3e356_size lin3e357_left lin3e357_first lin3e357_frozen lin3e357_path lin3e356_opening lin3e9_unit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma entry_total A X U V K L need (r:N) (d:Z) :
 A+X=K+U+8 -> need<=N.to_nat r ->
 (Z.of_nat K mod 4=0)%Z -> (Z.of_nat U mod 4=0)%Z ->
 (Z.of_nat V mod 4=0)%Z -> (Z.of_nat L mod 4=2)%Z ->
 (Z.of_N r mod 4=0)%Z -> (d mod 4=2)%Z ->
 ((Z.of_nat (A+V+X+(L+1+need)+(N.to_nat r-need))+d+2) mod 4=3)%Z.
Proof. intros. lia. Qed.
Theorem sweep_gate : (blank_width mod 4=3)%Z.
Proof.
 assert (Room:needed (t0 1)<=N.to_nat rear) by (rewrite five_t;exact actual_room).
 exact (entry_total (atB 5 1)
  (child_span (P0K 5) (left_gap 5 1 (cQ (S (P0K 5))))) (pair_width 5 1) (pair_width 5 3)
  (lsLen (shed (P0K 5))) (length (fzBL (front (t0 1)) 0)) (needed (t0 1)) rear first_death
  (first_span 5 1 ltac:(lia) ltac:(change (2<=4);lia)) Room
  (shed_four _) first_width width_five frozen_low lin3z07_low.rear_low (gap_mod 1 0%N eq_refl)).
Qed.
