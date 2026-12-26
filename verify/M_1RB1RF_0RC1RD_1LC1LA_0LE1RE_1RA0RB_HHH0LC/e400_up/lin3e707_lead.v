From Coq Require Import Arith List ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e36_res lin3e96_ind lin3e137_cnt lin3e478_seed lin3e478_ratio lin3e705_end lin3e706_shape.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_fit k i a x :
 3<=k -> (x=pK k+6-4*Z.of_nat i)%Z -> expOK i (a+2) ->
 bracket (cqK k) x a -> (capK k<=tokJ k i (a+2))%Z.
Proof.
 intros K L E (X & T & _).
 apply (proj2 (cross_Y k K i (a+2) ltac:(lia) E)).
 unfold Yq. rewrite p2_pow.
 replace (a+2-2) with a by lia.
 change (5*(1479*cqK k*1021^Z.of_nat a*2^(4*Z.of_nat i-6-8*Z.of_nat a))<2^pK k)%Z.
 set (e:=(4*Z.of_nat i-6-8*Z.of_nat a)%Z).
 assert (A:(0<=e)%Z) by (unfold expOK in *;unfold e;lia).
 replace (5*(1479*cqK k*1021^Z.of_nat a*2^e))%Z with (price (cqK k) a*2^e)%Z by (unfold price;ring).
 replace (2^pK k)%Z with (limit x a*2^e)%Z.
 - apply Z.mul_lt_mono_pos_r;[apply Z.pow_pos_nonneg;lia|exact T].
 - unfold limit. rewrite <-Z.pow_add_r by (unfold e in *;lia). f_equal. unfold e. lia.
Qed.
Lemma terminal_cap m :
 let k:=S m+2 in let i:=i0K k+(nnL m-2) in
 Nat.even m=true -> leftCount m=1 ->
 expOK i 4 /\ (capK k<=tokJ k i 4)%Z.
Proof.
 intros k i E L. pose proof (final_exp m) as D. cbv zeta in D.
 unfold endIndex,tailSeed in D. rewrite E,L in D.
 replace (nnL m+1-1) with (nnL m) in D by lia.
 change (expOK i 4) in D. split;[assumption|].
 destruct (seed_cases m) as (_ & T).
 unfold tailSeed in T. rewrite E,L in T.
 pose proof (stack_eq m). fold k in H.
 assert (N:2<=nnL m).
 { unfold nnL. pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
   unfold kL,i0K in *. rewrite E. lia. }
 pose proof (align_last m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 exact (price_fit k i 2 (start_at k (tailOffset m)) ltac:(unfold k;lia) ltac:(lia) D T).
Qed.
