From L3 Require Import e37_to_e127_toti e39_to_w48_pow.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require lin3e35_kap.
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
