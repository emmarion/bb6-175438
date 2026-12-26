From L3 Require lin3r20_jumpc lin3s7_blk.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e508_dist lin3e83_law lin3e92_crossz lin3e92_inv lin3e493_match lin3e493_land lin3e506_land lin3e508_bound lin3e508_size lin3e92_wok lin3e485_value lin3e508_value lin3e508_land lin3e509_shift lin3e509_factor lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma reduced_word y x h k :
 residue15 y k (-32) -> (3<=k<=S h)%nat ->
 Z.of_N y mod mZ h=Z.of_N x ->
 (x mod 64=32)%N.
Proof.
 intros H K R. destruct (keep15 y 3 k (-32) ltac:(lia) H) as [z E].
 change (p4 3) with 64 in E. apply N2Z.inj. rewrite N2Z.inj_mod,<-R.
 change (Z.of_N 64) with 64. change (Z.of_N 32) with 32.
 assert (L:(64|mZ h)) by (unfold mZ;change 64 with (4^3);apply pow_div92;lia).
 destruct L as [a A]. rewrite A,Z.mul_comm,(Z.rem_mul_r _ 64 a) by (pose proof (mZ_pos h);lia).
 rewrite (Z.mul_comm 64 (_ mod a)),Z.mod_add,Z.mod_mod by lia.
 pose proof (Z.mod_pos_bound (Z.of_N y) 64 ltac:(lia)). rewrite Z.mod_eq in * by lia. lia.
Qed.
Lemma lower_word ka i j m h :
 (20<=ka)%nat -> (2<=j<=m)%nat -> (i=m+2*j)%nat ->
 (8<=m)%nat -> (2*m<=ka)%nat -> (S h=ka+(8*m+12))%nat ->
 let P:=PK ka in let r:=remT ka i j in
 exists x, (4*x+28<4^N.of_nat h)%N /\ (x mod 64=32)%N /\ lin3s7_blk.okW (lin3s7_blk.lowW x h) /\
 r mod mZ h=(AP P+1-Z.of_N x) mod mZ h.
Proof.
 intros K J I M T W P r.
 pose proof (uniform_lower ka i j K (proj1 J) ltac:(lia) ltac:(lia)) as L.
 fold P r in L. apply (proj2 (lower_iff P _ ltac:(unfold P,PK;lia))) in L.
 destruct L as (_ & _ & Y & _ & _ & u & d & D & _ & O & _). rewrite <-D in O.
 destruct (early_data ka i j ltac:(lia) (proj1 J) ltac:(lia)) as (_ & [B _] & _). fold r in B.
 pose proof (low_ident ka i j m K (proj1 J) I M) as F. fold r in F.
 set (y:=Z.to_N (Y1 P (Z.to_N r))) in *.
 assert (V:Z.of_N y=AP P+1-r).
 { unfold y. rewrite Z2N.id by exact Y. unfold Y1. rewrite N2Z.inj_div,Z2N.id by lia.
   change (Z.of_N 4) with 4. rewrite Z.mod_eq in F by lia. lia. }
 destruct (residue_total ka i j m y K (proj1 J) I M T V) as [X [z A]].
 destruct (whole_amount ka m j ltac:(lia) J) as (x & E & U).
 rewrite <-W,quad_step in U. rewrite <-E,<-W,p4_eq in A. fold (mZ h) in A.
 assert (R:Z.of_N y mod mZ h=Z.of_N x).
 { rewrite (cancel15 h (Z.of_N x) (Z.of_N y) (-z)) by (ring_simplify;lia).
   apply Z.mod_small. unfold mZ. rewrite <-p4_eq,quad_step. lia. }
 exists x. split.
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,lin3e485_value.radix,<-p4_eq. change (4*Z.of_N x+28<p4 h).
   pose proof (factor_fits ka m j J) as (_ & _ & _ & B1). rewrite <-W,quad_step in B1.
   pose proof (quad_le 6 h ltac:(clear - K W;lia)) as B2. change (p4 6) with 4096 in B2. clear - E B1 B2. lia. }
 split;[exact (reduced_word y x h (2*m) X ltac:(clear - T M W;lia) R)|].
 split.
 - assert (H:(h<=P)%nat) by (clear - K W T;pose proof (pK_big ka ltac:(lia));unfold P,pK,PK in *;lia).
   pose proof (retain_ok _ _ h H O) as G. rewrite lin3r20_jumpc.lowW_mod in G.
   replace (y mod 4^N.of_nat (S h))%N with x in G;[exact G|].
   apply N2Z.inj. rewrite N2Z.inj_mod,radix. symmetry. exact R.
 - rewrite <-R. replace r with (AP P+1-Z.of_N y) at 1 by lia.
   rewrite Zminus_mod_idemp_r. reflexivity.
Qed.
