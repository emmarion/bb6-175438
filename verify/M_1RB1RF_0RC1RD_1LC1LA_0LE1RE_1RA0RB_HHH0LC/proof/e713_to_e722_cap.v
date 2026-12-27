(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import e27_to_e28_merge e30_to_e40_chk e33_to_e115_p10 e39_to_w08_pow.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e713_cap.
Import lin3e35_kap lin3e37_lean lin3e38_sz lin3e42_fast.
Lemma og_bound A n l b c :
 1000000<=A -> 0<=n -> 12*n+4<=4*A -> 3*l=4*A-1 ->
 4*b=A*A -> 15*c<=128*(A*A) ->
 -32*(A*((24*l-9*n-4)+(-12*l-3*n-16))-c)+2048*b+12-4*(2*(n+1)+2)-8+
 (8*l+11*n+42)<=1024*(A*A).
Proof.
 intros. assert (0<=A*((24*l-9*n-4)+(-12*l-3*n-16))) by (apply Z.mul_nonneg_nonneg;lia).
 assert (1000000*A<=A*A) by nia. lia.
Qed.
Theorem merge_cap k : (3<=k)%nat ->
 let A:=4^Z.of_nat (PK k) in OGK k<=1024*(A*A).
Proof.
 intros K A. pose proof (regP k K) as R.
 rewrite <-(OGf_eq (PK k) (regA_PL k 0 K)).
 unfold OGf,PEf,KRf,Cwf,Lz,cKf.
 replace (Z.of_nat (2*S (PK k)+2)) with (2*(Z.of_nat (PK k)+1)+2) by lia.
 apply og_bound.
 - exact (A_big _ R).
 - lia.
 - exact (n_A _ R).
 - exact (L_A _ R).
 - unfold A. change 4 with (4^1) at 1. rewrite <-!Z.pow_add_r by lia. f_equal.
   pose proof (proj1 R). lia.
 - rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
   replace (16^Z.of_nat (PK k)) with (A*A) by (unfold A;rewrite <-Z.pow_mul_l;reflexivity).
   pose proof (A_big _ R). unfold A in *. lia.
Qed.
End lin3e713_cap.

Module lin3e722_cap.
Import lin3e27_merge lin3e38_sz lin3e42_fast lin3e9_unit lin3e38_lvk lin3e713_cap.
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
End lin3e722_cap.
