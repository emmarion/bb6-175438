From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e39_inst lin3e41_tow lin3e573_order lin3e579_class lin3e570_row lin3e573_scan lin3e15_ucls lin3e503_direct lin3e579_late lin3e579_speed lin3e579_tower lin3e270_range lin3e35_kap lin3e581_range lin3e584_row lin3e584_plan lin3e585_unit lin3e585_origin lin3e585_age.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition readyDigits k i t := k+2*i+15<=speed (S i)*(t+3).
Theorem mark_date k z u l :
 let i:=rowIndex z in let d:=profile k z in let r:=amount k z in
 60<=k -> z<=k -> startDigits k z -> l<=u ->
 ((valueAt d r u l mod mZ (dh d)=dc d)%Z <-> readyDigits k i (u-l)).
Proof.
 intros i d r K H V L.
 destruct (profile_width k z K H) as (B & _).
 assert (J:2*S (span k i)<=PbK k) by (unfold childH in B;unfold i;lia).
 rewrite (age_iff d r u l (proj1 (profile_ok k z K H))
   (generated_class k i (rowClass z) (span k i) 0 0 0 ltac:(lia) J) L).
 change (((lamT (S i)^Z.of_nat (u-l)*capital d r) mod mZ (span k i)=0)%Z <-> readyDigits k i (u-l)).
 unfold startDigits in V. fold d r in V. rewrite (scaled_width _ _ _ _ _ V). fold i. unfold readyDigits,span,digits.
 rewrite (Nat.mul_add_distr_l (speed (S i)) (u-l) 3).
 assert (8<=speed (S i)) by (unfold speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia).
 lia.
Qed.
Definition leftTests k z u :=
 let i:=rowIndex z in let d:=profile k z in let r:=amount k z in
 (forall l,l<=u/2 -> ~readyDigits k i (u-l) ->
    LandG (dcl d) (dP d) (Z.to_N (valueAt d r u l))) /\
 (~readyDigits k i (u-u/2) -> merge_test (dP d) (dD0 d) (rowPrice d r u)).
Lemma left_iff k z m u :
 let d:=profile k z in let r:=amount k z in
 60<=k -> z<=k -> startDigits k z -> (0<=capital d r)%Z ->
 priceRange d r m -> u<=maxAge m ->
 (individualTests d r u <-> leftTests k z u).
Proof.
 intros d r K H V B P U.
 destruct (profile_ok k z K H) as [D R].
 split;[intros [A F];exact (conj (fun l L _=>A l L) (fun _=>F))|].
 intros [A F]. split.
 - intros l L. destruct (le_dec (k+2*rowIndex z+15) (speed (S (rowIndex z))*(u-l+3))) as [J|J].
   + pose proof (valid_mark d r m u l D B P U L) as W.
     pose proof (proj1 (proj2 (proj2 (proj2 (proj2 D))))) as Land.
     exact (Land _ (proj2 (mark_date k z u l K H V ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)) J) W).
   + exact (A l L J).
 - destruct (le_dec (k+2*rowIndex z+15) (speed (S (rowIndex z))*(u-u/2+3))) as [J|J].
   + exact (proj2 (aligned_tests d r m u D eq_refl R B P U (proj2 (scan_date k z u K H V) J))).
   + exact (F J).
Qed.
