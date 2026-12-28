From L3 Require Import e134_to_i06_rear e478_to_e478_gen e83_to_e105_model e89_to_e701_range.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3e478_seed.
Import lin3e92_inv lin3e83_law lin3e478_ratio lin3e478_gen lin3e478_seed.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_block k i t x :
 (1<=t)%nat -> expOK i (2+t) ->
 x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 2^pK k<=160*Yq k i (2+t) ->
 limit x (t-1)<=price (cqK k) (t-1).
Proof.
 intros T E X Z0 Y.
 set (e:=4*Z.of_nat i-6-8*Z.of_nat (2+t-2)) in *.
 assert (P:0<=e) by (unfold e,expOK in *;lia).
 assert (H:0<2^e) by (apply Z.pow_pos_nonneg;lia).
 assert (A:2^pK k=65536*(limit x (t-1)*2^e)).
 { unfold limit. rewrite <-Z.pow_add_r by lia.
   change 65536 with (2^16). rewrite <-Z.pow_add_r by lia.
   f_equal. unfold e. lia. }
 assert (B:5*Yq k i (2+t)=1021*(price (cqK k) (t-1)*2^e)).
 { unfold Yq,price. rewrite p2_pow. fold e.
   replace (Z.of_nat (2+t-2)) with (1+Z.of_nat (t-1)) by lia.
   rewrite Z.pow_add_r by lia. change (1021^1) with 1021. ring. }
 rewrite A in Y.
 assert (L:0<limit x (t-1)) by (unfold limit;apply Z.pow_pos_nonneg;lia).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ H)).
 pose proof (Z.mul_pos_pos _ _ L H). lia.
Qed.
Theorem count_room k i t y a v :
 (1<=a<8)%nat -> bracket (cqK k) (start_at k y) a ->
 (1<=t)%nat -> expOK i (2+t) ->
 start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i ->
 2^pK k<=160*Yq k i (2+t) ->
 (final_count (cqK k) (start_at k y) a v+2<=t)%nat.
Proof.
 intros A B T E X D.
 destruct (all_schedules k y a v A B) as (_ & (H & L & _) & _).
 pose proof (price_block k i t (start_at k y+8*Z.of_nat v) T E ltac:(lia) H D) as F.
 destruct (le_dec (t-1) (final_count (cqK k) (start_at k y) a v)) as [J|J].
 - pose proof (below_price _ _ _ _ H J L). lia.
 - lia.
Qed.
