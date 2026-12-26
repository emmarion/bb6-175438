From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e573_order lin3e570_row lin3e573_scan lin3e573_land lin3e579_speed lin3e270_range lin3e581_range lin3e584_row lin3e584_plan lin3e584_test lin3e585_origin lin3e581_paid lin3e585_age lin3e585_hit lin3e585_marks.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition feeReady k i l := k+2*i+16<=speed (S i)*(1+2*l+3).
Definition beforeAlignment k z m :=
 let d:=profile k z in let r:=amount k z in
 (forall u,u<=maxAge m -> leftTests k z u) /\
 (forall l,l<=S m -> ~feeReady k (rowIndex z) l ->
    lin3e581_paid.accepts (dP d) (hitAt d r (1+4*l))).
Definition remaining k z m :=
 priceRange (profile k z) (amount k z) m /\ beforeAlignment k z m.
Theorem remaining_iff k z m :
 60<=k -> z<=k -> initialCredit k z -> startDigits k z ->
 (needTests k z m <-> remaining k z m).
Proof.
 intros K H C A. rewrite <-(tests_exact _ _ _ K H C).
 destruct (profile_ok k z K H) as [D R].
 destruct (profile_width k z K H) as (J & U0 & _).
 pose proof (proj1 C) as B.
 set (i:=rowIndex z) in *. set (d:=profile k z) in *. set (r:=amount k z) in *.
 split.
 - intros (P & T & F). split;[exact P|]. split.
   + intros u U. exact (proj1 (left_iff k z m u K H A B P U) (T u U)).
   + exact (fun l L _=>F l L).
 - intros (P & T & F).
   assert (W:forall u,u<=maxAge m -> individualTests d r u).
   { intros u U. exact (proj2 (left_iff k z m u K H A B P U) (T u U)). }
   split;[exact P|]. split;[exact W|].
   intros l L. destruct (le_dec (k+2*i+16) (speed (S i)*(1+2*l+3))) as [Y|Y];[|exact (F l L Y)].
   assert (Fund:forall v,S (1+4*l)<=v<=1+4*l+3 -> rowFund d r v).
   { intros v U. assert (V:v<=maxAge m) by (unfold maxAge;lia).
     exact (fund_range d r m v D R B P V (W v V)). }
   exists (childH k i),(childH k i),0.
   apply (precise_hit k i (rowClass z) (span k i) 0 0 0 r (1+4*l)
      ltac:(lia) ltac:(unfold i,rowIndex;lia) J U0 D
     (Fund (S (1+4*l)) ltac:(lia)) (Fund (S (S (1+4*l))) ltac:(lia))
     (proj1 (row_hit d r _ R B Fund)) A).
   replace (S (1+4*l)-S (1+4*l)/2) with (1+2*l) by
       (pose proof (Nat.div_mod (S (1+4*l)) 2 ltac:(lia));
        pose proof (Nat.mod_upper_bound (S (1+4*l)) 2 ltac:(lia));lia).
   unfold childH,span,digits. rewrite Nat.mul_add_distr_l in Y. lia.
Qed.
