From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e83_law lin3e92_crossz lin3e92_inv lin3e493_land lin3e35_cst lin3e485_value lin3e35_wok lin3e92_wok lin3e28_merge lin3e35_mwin lin3e509_test lin3e509_amount.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window_res ka h x r :
 (20<=ka)%nat -> (S h<=PK ka)%nat ->
 (4*x+28<4^N.of_nat h)%N ->
 let P:=PK ka in
 r mod mZ h=(AP P+1-Z.of_N x) mod mZ h ->
 Z.to_N ((12*Z.of_nat P+16+4*(r mod mZ h)) mod 4^Z.of_nat (S (S h)))=
 (4^N.of_nat (S (S h))-(4*x+28))%N.
Proof.
 intros K H U P R. fold P in H.
 set (M:=4^Z.of_nat (S (S h))).
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 pose proof (mZ_pos h).
 assert (V:0<Z.of_N (4*x+28)<M).
 { apply N2Z.inj_lt in U. rewrite lin3e485_value.radix in U.
   assert (D:4^Z.of_nat h<=M) by (unfold M;apply Z.pow_le_mono_r;lia). lia. }
 apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite lin3e485_value.radix;lia).
 rewrite lin3e485_value.radix. fold M.
 rewrite R,E,<- (Z.mul_mod_distr_l _ _ 4) by lia. rewrite Zplus_mod_idemp_r. rewrite <-E.
 pose proof (AP_K ka ltac:(lia)) as A. fold P in A. pose proof (pow4_L P) as Y.
 assert (G:(M | 4^Z.of_nat (S P))) by (unfold M;apply pow_div92;lia).
 destruct G as [a G].
 replace (12*Z.of_nat P+16+4*(AP P+1-Z.of_N x)) with
   (M-Z.of_N (4*x+28)+(8*a-1)*M) by (rewrite N2Z.inj_add,N2Z.inj_mul;ring_simplify;lia).
 clear - V. rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Theorem lower_window ka i j :
 (20<=ka)%nat -> (2<=j)%nat -> (2*j+8<=i<=12*ka)%nat -> (3*j<=i)%nat ->
 let P:=PK ka in let r:=remT ka i j in
 exists h, mwin true P (ka+4) h (Z.to_N ((12*Z.of_nat P+16+4*(r mod mZ h)) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros K J I L P r. destruct (le_dec (2*i) (ka+4*j)) as [D|D].
 2:{ exists (hK ka). unfold r. rewrite (remT_resH ka ltac:(lia) i j J (enough_exponent ka i j J ltac:(lia))).
     exact (mwin_K ka ltac:(lia)). }
 set (m:=(i-2*j)%nat).
 set (h:=(ka+(8*m+11))%nat).
 assert (W:(S h=ka+(8*m+12))%nat) by (unfold h;lia).
 assert (T:(2*m<=ka)%nat) by (unfold m;lia).
 assert (U:(2*(ka+4)+h+2<=P)%nat) by (pose proof (pK_big ka ltac:(lia));unfold P,PK,pK in *;lia).
 destruct (lower_word ka i j m h K ltac:(unfold m;lia) ltac:(unfold m;lia) ltac:(unfold m;lia) T W)
   as (x & B & Q & O & R). fold P r in R.
 exists h. unfold P. rewrite (window_res ka h x r K ltac:(fold P;lia) B R).
 exact (shared ka h x ltac:(lia) ltac:(lia) U B Q O).
Qed.
