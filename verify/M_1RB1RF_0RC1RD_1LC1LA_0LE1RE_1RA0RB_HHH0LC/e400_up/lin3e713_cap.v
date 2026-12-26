From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e38_sz lin3e42_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
