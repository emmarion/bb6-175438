From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e508_dist lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e510_spans lin3e508_bound lin3e510_credit lin3s7_blk lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma seeded_credit y b t k r c a :
 (6<=b<=t)%nat -> (t<=k)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 okW (lowW y b) -> residue15 y t c ->
 ~ (15|c) -> -p4 b<=c -> 2*c<=p4 b ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y k a ->
 okW (lowW y (k+r-1)).
Proof.
 intros H K T B O X D V W A L U Y. apply credit_ok. intros i I.
 destruct (le_dec i b) as [J0|J0];[exact (proj1 (credit_ok _ _) O i J0)|].
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(b<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le b e ltac:(lia)) as R.
   apply (large_step y i e c);try assumption;try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
 }
 set (e:=Nat.min (S i) k).
 assert (E:(r<=e /\ e<=S i /\ e<=k /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e k _ ltac:(lia) Y).
Qed.
