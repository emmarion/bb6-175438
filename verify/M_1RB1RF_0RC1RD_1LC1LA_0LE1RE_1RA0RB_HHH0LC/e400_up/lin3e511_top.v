From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e510_credit lin3e510_spans lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma headroom y : residue15 y 6 640 ->
 (y mod 256=128)%N /\ solvent y 0 0 5.
Proof.
 intros [z E]. change (p4 6) with 4096 in E.
 assert (D:(y mod 4096=1408)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N 4096) with 4096.
   change (Z.of_N 1408) with 1408. pose proof (Z.mod_pos_bound (Z.of_N y) 4096 ltac:(lia)).
   rewrite Z.mod_eq in * by lia. lia. }
 split.
 - pose proof (N.div_mod y 4096 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (16*(y/4096)+5));lia.
 - apply credit_ok. rewrite lowW_mod. change (4^N.of_nat 6)%N with 4096%N.
   rewrite D. apply okb_ok;reflexivity.
Qed.
Theorem upper_credit y t ka r a :
 (6<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 residue15 y t 640 ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 (y mod 256=128)%N /\ okW (lowW y (ka+r-1)).
Proof.
 intros K T B X A L U Y. destruct (headroom y (keep15 _ 6 t _ ltac:(lia) X)) as [R0 V]. split;[exact R0|]. apply credit_ok. intros i I.
 destruct (le_dec i 5) as [D|D].
 { exact (V i D). }
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(6<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 6 e ltac:(lia)) as R. change (p4 6) with 4096 in R.
   apply (large_step y i e 640);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v Eq]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
