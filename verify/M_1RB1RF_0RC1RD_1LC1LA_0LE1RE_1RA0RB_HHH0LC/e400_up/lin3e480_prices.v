From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e36_res lin3e35_hcr lin3e137_cnt lin3e83_law lin3e115_entry lin3e134_tok lin3e134_pat lin3e94_reg lin3e92_inv lin3e92_crossz.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_price ka i j :
 (6<=ka)%nat -> (2<=j<=3)%nat -> (i<=2*ka)%nat -> 0<=expZ i j ->
 capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I E.
 assert (K0:(3<=ka)%nat) by lia.
 assert (T:2*Z.of_nat ka+35<=xiZ ka i j).
 { unfold xiZ,pK. pose proof (PZ _ K0). pose proof (pow4_lin ka).
   pose proof (lK_Z ka ltac:(lia)). lia. }
 assert (U:1<=uK ka) by (unfold uK;pose proof (pow4_lin ka);lia).
 pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) T) as L.
 rewrite Z.pow_add_r,Z.pow_mul_r in L by lia.
 change ((2^2)^Z.of_nat ka) with (uK ka) in L.
 change (2^35) with 34359738368 in L.
 assert (C:0<cqK ka<=117*uK ka) by (unfold cqK;lia).
 assert (A:236640*cqK ka*1021^Z.of_nat (j-2)<2^xiZ ka i j).
 { assert (D:(j=2 \/ j=3)%nat) by lia. destruct D as [->| ->].
   - change (1021^Z.of_nat (2-2)) with 1. lia.
   - change (1021^Z.of_nat (3-2)) with 1021. lia. }
 split.
 - apply (proj2 (cross_Y ka K0 i j (proj1 J) E)).
   pose proof (proj2 (band_small ka K0 i j E) A).
   pose proof (Yq_pos ka K0 i j (proj1 J) E). lia.
 - unfold bandR. apply Z.leb_le. apply (proj1 (bandT_rem ka K0 i j (proj1 J) E)).
   apply (proj2 (bandT_small ka K0 i j (proj1 J) E)).
   unfold bB. apply Z.ltb_lt. exact A.
Qed.
