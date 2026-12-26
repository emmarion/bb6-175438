From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e508_dist lin3s7_blk lin3e508_bound lin3e510_size lin3e510_spans lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma child_low ka m j y :
 (18<=m<=ka)%nat -> 15*Z.of_N y=smallA m j+p4 ka*smallB m j ->
 residue15 y m 275 /\ (y mod 256=189)%N.
Proof.
 intros K E. destruct (early_a m j) as [z G].
 assert (H:residue15 y m 275).
 { apply (shrink15 y m ka 275 z ltac:(lia)). exists (smallB m j). rewrite <-G. exact E. }
 split;[exact H|].
 destruct (keep15 _ 4 m _ ltac:(lia) H) as [a D]. change (p4 4) with 256 in D.
 apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N 256) with 256. change (Z.of_N 189) with 189.
 pose proof (Z.mod_pos_bound (Z.of_N y) 256 ltac:(lia)). rewrite Z.mod_eq in * by lia. clear - D H0. lia.
Qed.
Theorem two_words ka m j y :
 (18<=m<=ka)%nat -> (2<=j<=m)%nat ->
 15*Z.of_N y=smallA m j+p4 ka*smallB m j ->
 let h:=(ka+widthR m-1)%nat in let M:=(4^N.of_nat (S h))%N in
 (8*y<M)%N ->
 (y mod 256=189)%N /\ okW (lowW (y+3) h) /\ okW (lowW (M-(2*y+2)) h).
Proof.
 intros K J E h M V. destruct (child_low ka m j y K E) as [[z G] R].
 pose proof (room_t m ltac:(lia)) as B.
 assert (T:(m<=widthR m)%nat) by (unfold widthR;lia).
 destruct (room_a m j J) as (A & L & _).
 assert (C:~(15|smallA m j+45)).
 { intros [v X]. unfold smallA in X. clear - X. lia. }
 assert (D:~(15| -2*smallA m j-30)).
 { intros [v X]. unfold smallA in X. clear - X. lia. }
 split;[exact R|]. split.
 - apply (sparse_ok _ m ka (widthR m) 320 (smallA m j+45));try assumption;try lia.
   + exists z. rewrite N2Z.inj_add. lia.
   + exists (smallB m j). rewrite N2Z.inj_add. lia.
 - assert (M0:Z.of_N M=p4 ka*p4 (widthR m)).
   { unfold M. rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
     rewrite <-p4_eq,<-quad_plus. f_equal. unfold h;lia. }
   assert (U:Z.of_N (M-(2*y+2))=Z.of_N M-(2*Z.of_N y+2)).
   { rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
   assert (X:residue15 (M-(2*y+2)) ka (-2*smallA m j-30)).
   { exists (15*p4 (widthR m)-2*smallB m j). rewrite U,M0. ring_simplify. lia. }
   apply (sparse_ok _ m ka (widthR m) (-580) (-2*smallA m j-30));try assumption;try lia.
   destruct (early_a m j) as [w W]. apply (shrink15 _ m ka _ (-2*w) ltac:(lia)).
   replace (-580+p4 m*(-2*w)) with (-2*smallA m j-30) by (rewrite W;ring).
   exact X.
Qed.
