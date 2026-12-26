From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_inv lin3e15_ucls lin3e15_cross lin3e39_ncfz.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e269_middle lin3e269_upper lin3e270_range lin3e270_words.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma short_word X P h :
 (2<=h)%nat -> (2*h+h+2<=P)%nat ->
 8*N.of_nat P+11<=4^N.of_nat h -> 4*X+20<4^N.of_nat h ->
 X mod 4=0 -> (X/4) mod 4=2 ->
 (exists s, okGS (lowW X h)=Some (LpN h,s) /\
   4^N.of_nat (S h)<=3*s+X+4*N.of_nat h+4) ->
 (exists s, okGS (lowW (4*X+8) (S h))=Some (LpN (S h),s) /\
   4^N.of_nat (S (S h))<=3*s+(4*X+8)+4*N.of_nat (S h)+4) ->
 WokG (Z.of_N X) ucb3 P h 3=true.
Proof.
 intros H L B U M R (s & E & D) (t & F & Y).
 rewrite (lin3s7_blk.pow4_S (S h)),(lin3s7_blk.pow4_S h) in Y.
 rewrite (lin3s7_blk.pow4_S h) in D.
 assert (A:X<4^N.of_nat (S h)) by (rewrite lin3s7_blk.pow4_S;lia).
 assert (G:Z.to_N ((Z.of_N X+uD ucb3-(3-3 mod 4)) mod mZ h)=X).
 { change (uD ucb3) with 0%Z. change (3-3 mod 4)%Z with 0%Z.
   rewrite Z.add_0_r,Z.sub_0_r,Z.mod_small;[apply N2Z.id|].
   pose proof (powN (S h)). change (0<=Z.of_N X<powZ 4 (S h))%Z. lia. }
 destruct (landing_shape X h H M R A) as (S0a & I1 & I2).
 unfold WokG. rewrite G. change (length (uvi ucb3)) with 1%nat.
 change (uvi ucb3) with [pB]. change (uvo ucb3) with [pB;pB].
 rewrite S0a,I1,I2,E,F,M,(proj2 (Nat.leb_le h P) ltac:(lia)),
   (proj2 (N.leb_le (N.of_nat (P-h)) s) ltac:(lia)),
   (proj2 (N.leb_le (N.of_nat (P-h)) t) ltac:(lia)).
 reflexivity.
Qed.
Local Opaque target sizeAt.
Theorem higher_landing ka i :
 (3<=ka)%nat -> (3<=i)%nat ->
 WokG (target ka i) ucb3 (sizeAt ka i) (span ka i) 3=true.
Proof.
 intros K I0. pose proof (in_range ka i K) as R.
 set (X:=Z.to_N (target ka i)).
 assert (E:Z.of_N X=target ka i) by (unfold X;rewrite Z2N.id;[reflexivity|unfold room in R;lia]).
 destruct (room_nat _ _ _ _ R E) as (L & B & _ & U).
 destruct (suffix_nat ka i X I0 E) as [M Y].
 rewrite <-E. refine (short_word X (sizeAt ka i) (span ka i) ltac:(unfold span;lia) L B U M Y _ _).
 - exact (proj2 (upper_word ka i 1 0 X (span ka i) K I0 (or_introl (conj eq_refl eq_refl))
     ltac:(lia) ltac:(unfold span;lia))).
 - exact (proj2 (upper_word ka i 4 8 (4*X+8) (S (span ka i)) K I0
     (or_intror (or_introl (conj eq_refl eq_refl))) ltac:(lia) ltac:(unfold span;lia))).
Qed.
