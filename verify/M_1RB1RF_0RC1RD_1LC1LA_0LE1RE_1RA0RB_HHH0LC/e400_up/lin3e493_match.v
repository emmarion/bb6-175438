From Coq Require Import List Arith Lia NArith ZArith Znumtheory Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e493_head lin3e493_slack lin3e36_res lin3e83_law lin3e92_crossz lin3e92_inv lin3e492_rem lin3e482_bill lin3e493_digits lin3e35_cst lin3e93_sweep.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma token_low ka i j m q :
 (2<=j)%nat -> (i=m+2*j)%nat -> (5<=m)%nat -> (q<=11)%nat ->
 exists z,Yq ka i j=Z.of_N (coeff j)*p4 (2*m+2)+p4 (S (ka+q))*z.
Proof.
 intros J I M Q. unfold Yq,cqK,lin3e83_law.uK,coeff.
 rewrite p2_pow,N2Z.inj_mul,N2Z.inj_pow,nat_N_Z.
 replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2*Z.of_nat (2*m+5)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4.
 change (Z.of_N 8235072) with 8235072. change (Z.of_N 1021) with 1021.
 rewrite !p4_eq.
 assert (E:4^Z.of_nat (2*m+5)=64*4^Z.of_nat (2*m+2)).
 { change 64 with (4^3). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (A:(4^Z.of_nat (S (ka+q)) | 4^(Z.of_nat ka+Z.of_nat (2*m+5)))) by (apply pow_div92;lia).
 rewrite Z.pow_add_r in A by lia. destruct A as [v V].
 exists (44370*1021^Z.of_nat (j-2)*v).
 rewrite E in V |- *.
 replace (4^Z.of_nat (S (ka+q))*(44370*1021^Z.of_nat (j-2)*v)) with
  (44370*1021^Z.of_nat (j-2)*(v*4^Z.of_nat (S (ka+q)))) by ring.
 rewrite <-V. ring.
Qed.
Lemma amount_low ka w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*(AP (PK ka)+1)=75-690*p4 ka+p4 w*z.
Proof.
 intros K W. destruct (factor4 w (S (PK ka)) ltac:(unfold PK;lia)) as [z E].
 pose proof (pow4_L (PK ka)) as L. rewrite E in L.
 rewrite AP_K by exact K. pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)).
 exists (30*z). rewrite (p4_eq ka). unfold PK in *. lia.
Qed.
Lemma cancel15 h x y z : 15*(x-y)=z*mZ h -> y mod mZ h=x mod mZ h.
Proof.
 intro H. apply div_mod_eq;[apply mZ_pos| |apply Z.mod_mod;pose proof (mZ_pos h);lia].
 rewrite (Z.mod_eq x (mZ h) ltac:(pose proof (mZ_pos h);lia)).
 replace (y-(x-mZ h*(x/mZ h))) with (-(x-y)+(x/mZ h)*mZ h) by ring.
 apply Z.divide_add_r;[apply Z.divide_opp_r|apply Z.divide_factor_r].
 apply (Gauss _ 3);[|apply mZ_rp3]. apply (Gauss _ 5);[|apply mZ_rp5].
 exists z. lia.
Qed.
Theorem low_digits ka i j d q p m :
 (2<=j)%nat -> (i=m+2*j)%nat -> (5<=m)%nat -> (ka=d+2*m)%nat ->
 prefix_ok j d q p ->
 let h:=(ka+q)%nat in
 remT ka i j mod mZ h=(AP (PK ka)+1-Z.of_N (Tv (digit p m))) mod mZ h.
Proof.
 intros J I M D F h. assert (K:(3<=ka)%nat) by lia. pose proof (proj1 F) as Q.
 assert (W:(2*S h<=P0K ka)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold pK,h in *. lia. }
 destruct (amount_low ka (S h) K W) as [z A].
 destruct (rem_digits ka i j (S h) K W J ltac:(unfold expOK;lia)) as [b B].
 destruct (token_low ka i j m q J I M ltac:(lia)) as [a T].
 destruct (word_value ka j d q p m F ltac:(lia)) as [c C].
 fold h in T,C. rewrite (p4_eq (S h)) in A,B,T. fold (mZ h) in A,B,T.
 apply (cancel15 _ _ _ (z+c-b+a)). ring_simplify. lia.
Qed.
