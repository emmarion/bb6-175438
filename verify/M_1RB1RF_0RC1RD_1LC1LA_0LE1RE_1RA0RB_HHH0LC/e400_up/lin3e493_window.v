From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e493_head lin3e493_tail lin3e493_slack lin3e92_inv lin3e493_match lin3e493_accept lin3e493_word lin3e493_test lin3e485_value.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma merge_residue ka i j d q p m :
 prefix_ok j d q p -> (2<=j)%nat -> (i=m+2*j)%nat ->
 (10<=ka)%nat -> (5<=m)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+q)%nat in let P:=PK ka in
 let M:=4^Z.of_nat (S (S h)) in
 Z.to_N ((12*Z.of_nat P+16+4*(remT ka i j mod mZ h)) mod M)=
 (4^N.of_nat (S (S h))-Tv (winX p m))%N.
Proof.
 intros F J I K B D h P M. pose proof (proj1 F) as Q.
 pose proof (low_digits ka i j d q p m J I B (eq_sym D) F) as R. cbv zeta in R. fold h P in R.
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 pose proof (mZ_pos h).
 assert (L:length (winX p m)=S h) by (unfold winX,h;rewrite (plen _ _ _ _ _ _ F);cbn [length];lia).
 pose proof (proj1 (win_top _ _ _ (proj1 (proj2 (proj2 (proj2 F)))) L)) as U.
 pose proof (proj1 (win_values p m)) as W.
 assert (V:0<Z.of_N (Tv (winX p m))<M).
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
 destruct G as [a G]. apply (f_equal Z.of_N) in W.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in W.
 change (Z.of_N (Tv (winX p m))=4*Z.of_N (Tv (digit p m))+28) in W.
 replace (12*Z.of_nat P+16+4*(AP P+1-Z.of_N (Tv (digit p m)))) with
   (M-Z.of_N (Tv (winX p m))+(8*a-1)*M) by (ring_simplify;lia).
 rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Theorem low_windows ka i j :
 (2<=j)%nat -> small_test j=true ->
 (2*j+5<=i)%nat -> (2*i<=ka+4*j)%nat ->
 exists q, (7<=q<=11)%nat /\
 let h:=(ka+q)%nat in let P:=PK ka in
 Wok P h (remT ka i j mod mZ h)=true /\
 mwin true P (ka+4) h (Z.to_N ((12*Z.of_nat P+16+4*(remT ka i j mod mZ h))
   mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros J T I H. set (m:=(i-2*j)%nat). set (d:=(ka-2*m)%nat).
 assert (E:(i=m+2*j)%nat) by (unfold m;lia).
 assert (D:(d+2*m=ka)%nat) by (unfold d;lia).
 destruct (widths j d T) as (q & p & F). exists q. split;[exact (proj1 F)|].
 cbv zeta. split.
 - rewrite (low_digits ka i j d q p m J E ltac:(lia) (eq_sym D) F).
   exact (prefix_accept ka j d q p m F ltac:(lia) ltac:(lia) D).
 - rewrite (merge_residue ka i j d q p m F J E ltac:(lia) ltac:(lia) D).
   exact (shared_test ka j d q p m F ltac:(lia) ltac:(lia) D).
Qed.
