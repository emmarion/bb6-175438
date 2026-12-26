From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e35_kap lin3e35_size lin3e27_merge lin3e29_stop lin3e35_wok lin3e35_mwin lin3e28_merge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma origin_shift p :
 Cw (S p) false = Cw (S p) true + 4^Z.of_nat (S (S p)).
Proof.
 pose proof (Kc_tf (S p)) as H. unfold Cw.
 rewrite N2Z.inj_pow,nat_N_Z in H. change (Z.of_N 4) with 4 in H. lia.
Qed.
Lemma low_D0 k : (3<=k)%nat ->
 let P:=PK k in
 2*4^Z.of_nat (S P)-(KR P+Cw (S P) false)+Z.of_N (6*LpN P-6)
 =12*Z.of_nat P+16-4^Z.of_nat (S (S P)).
Proof.
 intros K P. pose proof (D0_K k K) as E. fold P in E. rewrite origin_shift. lia.
Qed.
Lemma low_window k : (3<=k)%nat ->
 let P:=PK k in let h:=hK k in
 mwin true P (k+4) h (Z.to_N ((12*Z.of_nat P+16-4^Z.of_nat (S (S P))+4*clK k)
 mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros K P h.
 assert (U:(h<=P)%nat).
 { unfold h,P,hK,PK,P0K,lK. pose proof (LpN_lin (k-1)). destruct (Nat.odd k);lia. }
 pose proof (mwin_K k K) as W. fold P h in W.
 replace (12*Z.of_nat P+16-4^Z.of_nat (S (S P))+4*clK k)
 with (12*Z.of_nat P+16+4*clK k+(-4^Z.of_nat (P-h))*4^Z.of_nat (S (S h))).
 - rewrite Z.mod_add by (apply Z.pow_nonzero;lia). exact W.
 - rewrite Z.mul_opp_l, <-Z.pow_add_r by lia.
   replace (Z.of_nat (P-h)+Z.of_nat (S (S h))) with (Z.of_nat (S (S P))) by lia. ring.
Qed.
