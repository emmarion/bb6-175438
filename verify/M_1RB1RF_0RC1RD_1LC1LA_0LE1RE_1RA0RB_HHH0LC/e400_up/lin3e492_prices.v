From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e83_law lin3e92_crossz lin3e115_entry lin3e134_tok lin3e134_pat lin3e94_reg lin3e137_cnt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma linear_price ka i j :
 (6<=ka)%nat -> (2<=j)%nat -> (i<=12*ka)%nat -> 0<=expZ i j ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I E.
 assert (K0:(3<=ka)%nat) by lia.
 assert (T:2*Z.of_nat ka+25+10*Z.of_nat (j-2)<=xiZ ka i j).
 { unfold xiZ. pose proof (pK_big ka ltac:(lia)). unfold expZ in E. lia. }
 assert (U:1<=uK ka) by (unfold uK;pose proof (pow4_lin ka);lia).
 pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) T) as L.
 rewrite !Z.pow_add_r,!Z.pow_mul_r in L by lia.
 change ((2^2)^Z.of_nat ka) with (uK ka) in L.
 change (2^25) with 33554432 in L.
 assert (C:0<cqK ka<=117*uK ka) by (unfold cqK;lia).
 assert (A:236640*cqK ka*1021^Z.of_nat (j-2)<2^xiZ ka i j).
 { eapply Z.lt_le_trans;[|exact L].
   eapply Z.lt_le_trans with (m:=uK ka*33554432*1021^Z.of_nat (j-2)).
   - apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|lia].
   - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia]. }
 split.
 - apply (proj2 (cross_Y ka K0 i j J E)).
   pose proof (proj2 (band_small ka K0 i j E) A).
   pose proof (Yq_pos ka K0 i j J E). lia.
 - unfold bandR. apply Z.leb_le. apply (proj1 (bandT_rem ka K0 i j J E)).
   apply (proj2 (bandT_small ka K0 i j J E)).
   unfold bB. apply Z.ltb_lt. exact A.
Qed.
