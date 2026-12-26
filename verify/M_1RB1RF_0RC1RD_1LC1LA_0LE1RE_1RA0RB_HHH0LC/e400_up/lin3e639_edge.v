From L3 Require lin3e546_cut lin3e547_bounds lin3e549_bounds lin3e550_early lin3e550_first lin3e639_limit lin3e83_law.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e83_law lin3e547_bounds lin3e550_early lin3e549_bounds lin3e550_first.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque pK firstPrice lin3e617_path.clockAt lin3e637_depth.horizon.
From L3 Require Import lin3e546_cut lin3e639_limit.
Local Open Scope nat_scope.
Lemma need_Z D b m : length D=3 ->
 (Z.of_nat (need D b m)+131=256*(4^Z.of_nat b*(Z.of_nat m+3)))%Z.
Proof.
 intro H. pose proof (f_equal Z.of_nat (need_exact D b m H)) as X.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add in X. exact X.
Qed.
Lemma scale_bound b : (Z.of_nat b+1<=4^Z.of_nat b)%Z.
Proof. induction b;[exact (Z.le_refl 1)|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
Theorem final_horizon D b m x :
 length D=3 -> firstPrice (b+8) x -> (need D b m<=x <-> m<=10).
Proof.
 intros L X.
 pose proof (need_Z D b m L) as B. pose proof (scale_bound b) as P.
 assert (E:(4^Z.of_nat (b+8)=4^Z.of_nat b*65536)%Z).
 { rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. }
 split.
 - intro H. destruct (le_dec m 10);[assumption|].
   assert (U:(3584*4^Z.of_nat b<=Z.of_nat (need D b m)+131)%Z) by nia.
   exfalso. exact (Nat.lt_irrefl x (Nat.lt_le_trans _ _ _ (refuse_age (b+8) x (need D b m) ltac:(lia) X ltac:(lia)) H)).
 - intro H. assert (U:(Z.of_nat (need D b m)+131<=3328*4^Z.of_nat b)%Z) by nia.
   exact (admt_age (b+8) x (need D b m) ltac:(lia) X ltac:(lia)).
Qed.
Theorem seven_limit x : firstPrice 7 x -> 839<=x<=842.
Proof.
 intro X. split.
 - apply (proj1 (X 838)). apply safe_second;[lia|].
   pose proof (scale_level 7 ltac:(lia)) as T.
   change (3*pK 7=23*16384-11)%Z in T. lia.
 - pose proof (proj2 (proj2 (second_before_root 7 x ltac:(lia) X))) as T.
   assert (B:beyond x<846).
   { apply Nat.nle_gt. intro H.
     pose proof (lin3e546_cut.prior_limit 7 (callDate 846) (callDate (beyond x)) ltac:(lia) ltac:(unfold callDate;lia) T) as U.
     refine (late_date 7 (callDate 846) ltac:(lia) ltac:(unfold callDate;lia) _ U).
     pose proof (scale_level 7 ltac:(lia)) as E.
     change (3*pK 7=23*16384-11)%Z in E. change (pK 7<=125561+2*7+162)%Z. lia. }
   unfold beyond in B. pose proof (Nat.div_mod (x-200) 180 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (x-200) 180 ltac:(lia)). lia.
Qed.
