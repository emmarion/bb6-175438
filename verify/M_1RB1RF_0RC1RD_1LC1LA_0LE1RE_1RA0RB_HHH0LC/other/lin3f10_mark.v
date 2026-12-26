From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e36_res lin3e96_ind lin3e137_cnt lin3e478_seed lin3e705_end lin3e706_shape lin3e707_lead lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_index_odd m :
 let k:=S m+2 in let i:=i0K k+(nnL m-2) in
 Nat.even m=false -> leftCount m=1 ->
 expOK i 3 /\ (capK k<=tokJ k i 3)%Z /\
 (4*Z.of_nat i=pK k-2*Z.of_nat k-15)%Z.
Proof.
 intros k i E L. pose proof (final_exp m) as D. cbv zeta in D.
 unfold endIndex,tailSeed in D. rewrite E,L in D.
 replace (nnL m+1-1) with (nnL m) in D by lia.
 change (expOK i 3) in D. split;[assumption|].
 destruct (seed_cases m) as (_ & T).
 unfold tailSeed in T. rewrite E,L in T.
 pose proof (stack_eq m). fold k in H.
 assert (N:2<=nnL m).
 { unfold nnL. pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
   unfold kL,i0K in *. rewrite E. lia. }
 pose proof (align_last m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 split.
 - exact (price_fit k i 1 (start_at k (tailOffset m)) ltac:(unfold k;lia) ltac:(lia) D T).
 - unfold start_at,tailOffset in Z. rewrite E,L in Z. lia.
Qed.
Local Open Scope Z_scope.
Lemma floor_arith w U Y B X :
 0<w -> 16384<=U -> 0<=Y -> Y*(U*536870912)=1510059*(87+30*U)*w ->
 0<=B<=1921*(w*w*w) -> X=16*(w*w*w*w) -> 4*(Y*B)<=41*X.
Proof.
 intros W HU HY E HB ->.
 assert (A:Y*536870912<=45311000*w).
 { apply (Z.mul_le_mono_pos_r _ _ U);[lia|]. nia. }
 assert (C:Y*B<=Y*(1921*(w*w*w))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (0<w*w*w) by nia.
 assert (D:Y*536870912*(w*w*w)<=45311000*w*(w*w*w)) by (apply Z.mul_le_mono_nonneg_r;lia).
 nia.
Qed.
Theorem mark_floor m :
 let k:=(S m+2)%nat in let i:=(i0K k+(nnL m-2))%nat in
 (4<=m)%nat -> Nat.even m=false -> leftCount m=1%nat ->
 87*p4 (PK k)<=4*tokJ k i 3.
Proof.
 intros k i M E L. destruct (last_index_odd m E L) as (X & _ & I). fold k i in X,I.
 pose proof (p_big k ltac:(unfold k;lia)) as PB.
 unfold tokJ. cbv zeta. unfold Bq,Yq. cbv zeta. rewrite !p2_pow.
 set (p:=pK k) in *.
 change (Z.of_nat (3-2)) with 1.
 replace (4*Z.of_nat i-6-8*1) with (p-2*Z.of_nat k-29) by lia.
 assert (K0:0<=p-2*Z.of_nat k-29) by (unfold expOK in X;lia).
 set (w:=2^p). assert (W:2^211<=w) by (apply Z.pow_le_mono_r;unfold p,pK in *;lia).
 assert (W0:0<w) by (unfold w;apply Z.pow_pos_nonneg;lia).
 set (U:=lin3e83_law.uK k). assert (HU:16384<=U).
 { unfold U,lin3e83_law.uK. change 16384 with (4^7). apply Z.pow_le_mono_r;unfold k;lia. }
 set (Y:=1479*cqK k*1021^1*2^(p-2*Z.of_nat k-29)).
 assert (EY:Y*(U*536870912)=1510059*(87+30*U)*w).
 { unfold Y,cqK. fold U. unfold w.
   replace p with ((p-2*Z.of_nat k-29)+(2*Z.of_nat k+29)) at 2 by lia.
   rewrite (Z.pow_add_r 2 (p-2*Z.of_nat k-29)) by lia.
   rewrite (Z.pow_add_r 2 (2*Z.of_nat k)) by lia.
   rewrite Z.pow_mul_r by lia. change (2^2) with 4. fold (lin3e83_law.uK k). fold U.
   change (2^29) with 536870912. ring. }
 assert (Y0:0<=Y) by (unfold Y,cqK;fold U;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 replace (3*p+7) with (p+p+p+7) by lia. replace (2*p+5) with (p+p+5) by lia.
 replace (4*p+9) with (p+p+p+p+9) by lia.
 rewrite !Z.pow_add_r by lia. fold w.
 assert (EX:p4 (PK k)=16*(w*w*w*w)).
 { rewrite p4_eq. unfold PK. replace (Z.of_nat (2*P0K k+2)) with (p+p+2) by (unfold p,pK;lia).
   change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   replace (2*(p+p+2)) with (p+p+p+p+4) by lia. rewrite !Z.pow_add_r by lia. fold w. lia. }
 set (B:=15*(w*w*w*2^7)+3*(w*w*2^5)-w*2^2).
 assert (HB:0<=B<=1921*(w*w*w)) by (unfold B;change  (2^7) with 128;change (2^5) with 32;change (2^2) with 4;
   assert (V:4096<=w) by (apply Z.le_trans with (2:=W);vm_compute;discriminate);clear - V;
   assert (V2:0<=w*w) by apply Z.square_nonneg;
   assert (V3:96*(w*w)<=w*(w*w)) by (apply Z.mul_le_mono_nonneg_r;lia);
   assert (V1:w*1<=w*w) by (apply Z.mul_le_mono_nonneg_l;lia);lia).
 pose proof (floor_arith w U Y B _ W0 HU Y0 EY HB EX) as F.
 assert (Q:0<=(320*U+103+Y)/5) by (apply Z.div_pos;lia).
 change (2^9) with 512. change (2^3) with 8. rewrite EX. rewrite EX in F. revert F Q W0. generalize ((320*U+103+Y)/5). generalize (Y*B). generalize (w*w*w*w). generalize w. clear. intros;lia.
Qed.
