(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d40_to_r20_jumpc e30_to_e40_chk e38_to_e772_index e481_to_e597_fixed e503_to_e537_digit e522_to_e567_amount e534_to_e575_words
 e92_to_e509_factor.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e531_spans.
Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e508_bound lin3e93_sweep lin3e510_credit lin3e510_spans.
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
End lin3e531_spans.

Module lin3e563_words.
Import lin3e508_dist lin3e481_width lin3s7_blk lin3e508_bound lin3e531_spans lin3e563_width lin3e93_sweep.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched lin3e229_hit.hitY.
Lemma fitting_words ka t r w y :
 fitPrice ka t r w ->
 15*Z.of_N y=(32285+87*w)+p4 ka*(160000+30*w) ->
 let h:=(ka+r-1)%nat in let M:=(4^N.of_nat (S h))%N in
 let a:=(M-(2*y+2))%N in
 (8*y<M)%N ->
 ((y+1) mod 4=0)%N /\ (a mod 4=0)%N /\
 okW (lowW (y+1) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros ((T & J0 & _) & V & [u Eq] & [q Q] & C & L & _) E h M a U.
 assert (K:(t<=ka)%nat) by lia.
 set (b:=87*q).
 assert (D:32285+87*w=32285+p4 t*b) by (unfold b;rewrite Q;ring).
 assert (H:residue15 (y+1) ka ((32285+87*w)+15)).
 { exists ((160000+30*w)). rewrite N2Z.inj_add. lia. }
 assert (J:residue15 (y+1) t 32300).
 { apply (shrink15 _ t ka _ b K). replace (32300+p4 t*b) with ((32285+87*w)+15) by lia. exact H. }
 assert (R:((y+1) mod 4=0)%N).
 { destruct (initial _ _ (keep15 _ 9 t _ ltac:(lia) J) (or_introl eq_refl)) as [[_ W]|[[X _]|[X _]]];try discriminate.
   pose proof (N.div_mod (y+1) 262144 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (65536*((y+1)/262144)+44229));(clear - H0 W h;lia). }
 assert (M0:Z.of_N M=p4 ka*p4 (r)).
 { unfold M. rewrite radix_Z,<-quad_plus. f_equal. unfold h;(clear - J0 T h;lia). }
 assert (AU:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 assert (X:residue15 a ka (-2*(32285+87*w)-30)).
 { exists (15*p4 (r)-2*(160000+30*w)). rewrite AU,M0. ring_simplify. clear - AU E Eq M M0 Q R a h;lia. }
 assert (Y:residue15 a t (-64600)).
 { apply (shrink15 _ t ka _ (-2*b) K).
   replace (-64600+p4 t*(-2*b)) with (-2*(32285+87*w)-30) by (rewrite D;ring). exact X. }
 assert (A:(a mod 4=0 /\ 4<=a)%N).
 { destruct (initial _ _ (keep15 _ 9 t _ ltac:(lia) Y) (or_intror (or_introl eq_refl))) as [[X0 _]|[[_ W]|[X0 _]]];try discriminate.
   pose proof (N.div_mod a 262144 ltac:(clear;lia)). split;[|lia]. symmetry;apply (N.mod_unique _ _ (65536*(a/262144)+42614));(clear - H0 M W a h;lia). }
 split;[exact R|]. destruct A as [A B]. split;[exact A|]. split.
 - apply (upper_credit _ t ka (r) 32300 ((32285+87*w)+15));try unfold origin;try assumption;try lia.
   intros [v F]. rewrite Eq in F. clear - F. lia.
 - split.
   + apply (upper_credit _ t ka (r) (-64600) (-2*(32285+87*w)-30));try unfold origin;try assumption;try lia.
     intros [v F]. rewrite Eq in F. clear - F. lia.
   + apply (upper_credit _ t ka (r) (-64660) (-2*(32285+87*w)-90));try unfold origin;try assumption;try lia.
     * destruct Y as [q0 W]. exists q0. rewrite N2Z.inj_sub by exact B. change (Z.of_N 4) with 4. clear - B W a h;lia.
     * intros [v F]. rewrite Eq in F. clear - F. lia.
     * destruct X as [q0 W]. exists q0. rewrite N2Z.inj_sub by exact B. change (Z.of_N 4) with 4. clear - B W a h;lia.
Qed.
End lin3e563_words.
