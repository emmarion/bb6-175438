From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e93_sweep lin3e510_credit lin3e510_spans.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition seed c := c=3200 \/ c= -6400 \/ c= -6580.
Lemma early y c : residue15 y 7 c -> seed c ->
 ((c=3200 /\ (y mod 16384=11136)%N) \/
  (c= -6400 /\ (y mod 16384=10496)%N) \/
  (c= -6580 /\ (y mod 16384=10484)%N)).
Proof.
 intros [z E] C. change (p4 7) with 16384 in E.
 pose proof (Z.mod_pos_bound (Z.of_N y) 16384 ltac:(lia)).
 destruct C as [->|[->| ->]];[left|right;left|right;right];split;try reflexivity;
 apply N2Z.inj;rewrite N2Z.inj_mod;
 change (Z.of_N 16384) with 16384;rewrite Z.mod_eq in * by lia;
 first [change (Z.of_N 11136) with 11136;lia|change (Z.of_N 10496) with 10496;lia|change (Z.of_N 10484) with 10484;lia].
Qed.
Lemma early_ok y c : residue15 y 7 c -> seed c -> solvent y 0 0 6.
Proof.
 intros E C. apply credit_ok. rewrite lowW_mod.
 change (4^N.of_nat 7)%N with 16384%N.
 destruct (early y c E C) as [[_ ->]|[[_ ->]|[_ ->]]];apply okb_ok;reflexivity.
Qed.
Theorem carry_credit y t ka r c a :
 (7<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 seed c -> residue15 y t c ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 okW (lowW y (ka+r-1)).
Proof.
 intros K T B C X A L U Y. unfold seed in C. apply credit_ok. intros i I.
 destruct (le_dec i 6) as [D|D].
 { exact (early_ok y c (keep15 _ 7 t _ ltac:(lia) X) C i D). }
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(7<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 7 e ltac:(lia)) as R. change (p4 7) with 16384 in R.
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
