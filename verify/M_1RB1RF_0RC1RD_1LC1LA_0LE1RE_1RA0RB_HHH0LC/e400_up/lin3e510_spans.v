From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e503_price lin3e508_dist lin3s7_blk lin3e508_bound lin3e93_sweep lin3e510_credit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma large_step y i e c : (6<=e<=S i)%nat ->
 120*Z.of_nat (S i)<=p4 e ->
 residue15 y e c -> ~ (15|c) -> -p4 e<=c -> 2*c<=p4 e ->
 0<=funds y 0 0 i.
Proof.
 intros [L U] P H B A C. pose proof (sign_dist y e c H B A C).
 pose proof (dist_le y e (S i) U). pose proof (credit_dist y 0 0 i).
 assert (distance y 1<=4).
 { unfold distance. change (p4 1) with 4. pose proof (Z.mod_pos_bound (Z.of_N y) 4 ltac:(lia));lia. }
 cbn [Nat.add] in *. lia.
Qed.
Lemma scale_bound e : (6<=e)%nat -> 240*Z.of_nat e<=p4 e.
Proof. intro H. induction H;[change (p4 6) with 4096;lia|rewrite quad_step;lia]. Qed.
Theorem sparse_ok y t ka r c a :
 (6<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 (c=320 \/ c= -580) -> residue15 y t c ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 intros K T B C X A L U Y. apply credit_ok. intros i I.
 destruct (le_dec i 5) as [D|D].
 { exact (initial_ok y c (keep15 _ 6 t _ ltac:(lia) X) C i D). }
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(6<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 6 e ltac:(lia)) as R. change (p4 6) with 4096 in R.
   apply (large_step y i e c);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v V]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
