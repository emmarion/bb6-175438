From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e486_accept lin3e486_res lin3e485_value lin3e92_inv lin3e487_word lin3e487_test.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma merge_residue ka d m :
 (10<=ka)%nat -> (5<=m)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in let i:=(m+5)%nat in let P:=PK ka in
 let M:=4^Z.of_nat (S (S h)) in
 Z.to_N ((12*Z.of_nat P+16+4*(remT ka i 3 mod mZ h)) mod M)=
 (4^N.of_nat (S (S h))-Tv (winX d m))%N.
Proof.
 intros K B D h i P M.
 pose proof (digit_match3 ka d m K B D) as R. cbv zeta in R. fold h i P in R.
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 pose proof (mZ_pos h).
 assert (L:length (winX d m)=S h) by (unfold winX,h;rewrite prefix_len3;cbn [length];lia).
 pose proof (proj1 (win_top _ _ _ L)) as U.
 pose proof (proj1 (win_values d m)) as W.
 assert (V:0<Z.of_N (Tv (winX d m))<M).
 { apply (f_equal Z.of_N) in W. rewrite !N2Z.inj_add,!N2Z.inj_mul in W.
   apply N2Z.inj_le in U. rewrite N2Z.inj_add,!radix in U.
   pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S h)) ltac:(lia) ltac:(lia)). unfold M. lia. }
 apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite radix;lia). rewrite radix. fold M.
 rewrite R,E,<- (Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r. rewrite <-E.
 pose proof (AP_K ka ltac:(lia)) as A. fold P in A.
 pose proof (pow4_L P) as Y.
 assert (G:(M | 4^Z.of_nat (S P))).
 { unfold M. apply pow_div92. unfold P,PK,P0K,lK,h. pose proof (LpN_lin (ka-1)). lia. }
 destruct G as [q G]. apply (f_equal Z.of_N) in W.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in W.
 change (Z.of_N (Tv (winX d m))=4*Z.of_N (Tv (digits3 d m))+28) in W.
 replace (12*Z.of_nat P+16+4*(AP P+1-Z.of_N (Tv (digits3 d m)))) with
   (M-Z.of_N (Tv (winX d m))+(8*q-1)*M) by (ring_simplify;lia).
 rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Theorem third_window ka i :
 (10<=ka)%nat -> (10<=i)%nat -> (2*i<=ka+10)%nat ->
 let h:=(ka+7)%nat in let P:=PK ka in
 mwin true P (ka+4) h (Z.to_N ((12*Z.of_nat P+16+4*(remT ka i 3 mod mZ h))
   mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros K I J h P. set (m:=(i-5)%nat). set (d:=(ka-2*m)%nat).
 assert (D:(d+2*m=ka)%nat) by (unfold d,m;lia).
 pose proof (merge_residue ka d m K ltac:(unfold m;lia) D) as R.
 cbv zeta in R. replace (m+5)%nat with i in R by (unfold m;lia). fold h P in R.
 rewrite R. exact (test3 ka d m K D).
Qed.
