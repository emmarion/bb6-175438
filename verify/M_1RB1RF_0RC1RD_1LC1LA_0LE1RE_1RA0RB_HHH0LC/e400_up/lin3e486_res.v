From Coq Require Import List Arith Lia NArith ZArith Znumtheory Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e83_law lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e486_third lin3e486_accept lin3e486_value.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma amount_balance3 ka i :
 (10<=ka)%nat -> (8<=i<=2*ka)%nat ->
 let r:=remT ka i 3 in let y:=Yq ka i 3 in
 15*(AP (PK ka)+1-r)=
  30*4^Z.of_nat (S (PK ka))+15*2^(pK ka+3)-5*Bq ka*y+
  320*lin3e83_law.uK ka-32+y.
Proof.
 intros K I r y. assert (H:(3<=ka)%nat) by lia.
 pose proof (tok_div3 ka H i 3 ltac:(lia) ltac:(unfold expOK;lia)) as D.
 rewrite KRv_eq in D by exact H. fold r in D.
 destruct (Yq_form ka i 3 ltac:(lia) ltac:(lia)) as (z & Z0 & _).
 rewrite (tokJ_5 _ _ _ _ Z0) in D. unfold KRv in D. rewrite !p2_pow in D.
 rewrite AP_K by exact H. pose proof (pow4_L (PK ka)).
 pose proof (pK_l ka). pose proof (uK_l ka ltac:(lia)).
 assert (U:Z.of_nat (PK ka)=2*pK ka+2) by (unfold PK,pK;lia).
 unfold y. rewrite Z0. ring_simplify in D. ring_simplify. lia.
Qed.
Lemma low_amount3 ka m :
 let i:=(m+5)%nat in
 Yq ka i 3=131375133*4^Z.of_nat (2*m+3)+45301770*4^(Z.of_nat ka+Z.of_nat (2*m+3)).
Proof.
 intro i. unfold Yq,cqK,lin3e83_law.uK. rewrite p2_pow.
 change (Z.of_nat (3-2)) with 1. rewrite Z.pow_1_r.
 replace (4*Z.of_nat i-6-8*1) with (2*Z.of_nat (2*m+3)) by (unfold i;lia).
 rewrite Z.pow_mul_r,Z.pow_add_r by lia. change (2^2) with 4. ring.
Qed.
Theorem digit_match3 ka d m : (10<=ka)%nat -> (5<=m)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in let i:=(m+5)%nat in
 remT ka i 3 mod mZ h = (AP (PK ka)+1-Z.of_N (Tv (digits3 d m))) mod mZ h.
Proof.
 intros K M D h i. pose proof (pK_big ka ltac:(lia)) as B.
 pose proof (amount_balance3 ka i K ltac:(unfold i;lia)) as A. cbv zeta in A.
 pose proof (low_amount3 ka m) as U. cbv zeta in U. fold i in U.
 pose proof (digit_formula3 ka d m D) as V. fold h in V.
 assert (T:(mZ h | 4^Z.of_nat (S (PK ka)))).
 { unfold mZ,h. apply pow_div92. unfold PK,pK in *. lia. }
 assert (R:(mZ h | Bq ka)).
 { unfold Bq. rewrite !p2_pow. apply Z.divide_sub_r;[apply Z.divide_add_r|].
   - apply Z.divide_mul_r. apply mZ_div2. unfold h. lia.
   - apply Z.divide_mul_r. apply mZ_div2. unfold h. lia.
   - apply mZ_div2. unfold h. lia. }
 assert (P:(mZ h | 2^(pK ka+3))) by (apply mZ_div2;unfold h;lia).
 assert (Q:(mZ h | 4^(Z.of_nat ka+Z.of_nat (2*m+3)))).
 { unfold mZ,h. apply pow_div92. lia. }
 apply div_mod_eq;[apply mZ_pos| |apply Z.mod_mod;pose proof (mZ_pos h);lia].
 set (x:=AP (PK ka)+1-Z.of_N (Tv (digits3 d m))).
 rewrite (Z.mod_eq x (mZ h) ltac:(pose proof (mZ_pos h);lia)).
 replace (remT ka i 3-(x-mZ h*(x/mZ h))) with (-(x-remT ka i 3)+(x/mZ h)*mZ h) by ring.
 apply Z.divide_add_r;[apply Z.divide_opp_r|apply Z.divide_factor_r].
 apply (Gauss _ 3);[|apply mZ_rp3].
 apply (Gauss _ 5);[|apply mZ_rp5].
 replace (5*(3*(x-remT ka i 3))) with
   (30*4^Z.of_nat (S (PK ka))+15*2^(pK ka+3)-5*Bq ka*Yq ka i 3+
    45301770*4^(Z.of_nat ka+Z.of_nat (2*m+3))+Z.of_N (carry3 d)*mZ h).
 2:{ unfold x. unfold lin3e83_law.uK in A. lia. }
 apply Z.divide_add_r;[apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|]|].
 - apply Z.divide_mul_r. exact T.
 - apply Z.divide_mul_r. exact P.
 - apply Z.divide_mul_l. apply Z.divide_mul_r. exact R.
 - apply Z.divide_mul_r. exact Q.
 - apply Z.divide_factor_r.
Qed.
