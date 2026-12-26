From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_merge lin3e38_sz lin3e42_fast lin3e9_unit lin3e38_lvk lin3e713_cap.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem og_full P : RegA P ->
 let A:=4^Z.of_nat P in let O:=OGc (S P) (KR P) true in
 128*(A*A)<=O<=1024*(A*A).
Proof.
 intros R A O. destruct R as [D T]. unfold O. split.
 - pose proof (OG_R _ D). pose proof (A_big _ D).
   assert (1000000*A<=A*A) by (unfold A;nia). unfold A in *. lia.
 - rewrite <-(OGf_eq P (conj D T)).
 unfold OGf,PEf,KRf,Cwf,Lz,cKf.
 replace (Z.of_nat (2*S P+2)) with (2*(Z.of_nat P+1)+2) by lia.
 apply og_bound.
   + exact (A_big _ D).
   + lia.
   + exact (n_A _ D).
   + exact (L_A _ D).
   + unfold A. change 4 with (4^1) at 1. rewrite <-!Z.pow_add_r by lia. f_equal.
   pose proof (proj1 D). lia.
   + rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
   replace (16^Z.of_nat P) with (A*A) by (unfold A;rewrite <-Z.pow_mul_l;reflexivity).
   pose proof (A_big _ D). unfold A in *. lia.
Qed.
