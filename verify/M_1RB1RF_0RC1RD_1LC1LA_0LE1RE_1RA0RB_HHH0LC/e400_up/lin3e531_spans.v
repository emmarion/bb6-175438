From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e93_sweep lin3e510_credit lin3e510_spans.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition origin c := c=32300 \/ c= -64600 \/ c= -64660.
Lemma initial y c : residue15 y 9 c -> origin c ->
 ((c=32300 /\ (y mod 262144=176916)%N) \/
  (c= -64600 /\ (y mod 262144=170456)%N) \/
  (c= -64660 /\ (y mod 262144=170452)%N)).
Proof.
 intros [z E] C. change (p4 9) with 262144 in E.
 pose proof (Z.mod_pos_bound (Z.of_N y) 262144 ltac:(lia)).
 destruct C as [->|[->| ->]];[left|right;left|right;right];split;try reflexivity;
 apply N2Z.inj;rewrite N2Z.inj_mod;
 change (Z.of_N 262144) with 262144;rewrite Z.mod_eq in * by lia;
 first [change (Z.of_N 176916) with 176916;lia|change (Z.of_N 170456) with 170456;lia|change (Z.of_N 170452) with 170452;lia].
Qed.
Lemma initial_ok y c : residue15 y 9 c -> origin c -> solvent y 0 0 8.
Proof.
 intros E C. apply credit_ok. rewrite lowW_mod.
 change (4^N.of_nat 9)%N with 262144%N.
 destruct (initial y c E C) as [[_ ->]|[[_ ->]|[_ ->]]];apply okb_ok;reflexivity.
Qed.
Theorem upper_credit y t ka r c a :
 (9<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 origin c -> residue15 y t c ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 intros K T B C X A L U Y. unfold origin in C. apply credit_ok. intros i I.
 destruct (le_dec i 8) as [D|D].
 { exact (initial_ok y c (keep15 _ 9 t _ ltac:(lia) X) C i D). }
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(9<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 9 e ltac:(lia)) as R. change (p4 9) with 262144 in R.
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
