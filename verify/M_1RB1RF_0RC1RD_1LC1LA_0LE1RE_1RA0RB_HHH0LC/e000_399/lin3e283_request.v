From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_rule lin3e263_period lin3e281_clock lin3e283_age lin3e283_test.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint final_age m z Q :=
 match m with
 | 0=> age z (Q+1)
 | S t=> final_age t (over z) (age z Q)
 end.
Lemma age_required d ds e z Q r top :
 canPay (d::ds) e z Q r top -> appendRow (d::ds) e z Q=[e] ->
 final_age (length ds) z Q=1.
Proof.
 revert d z Q r. induction ds as [|f ds IH];intros d z Q r.
 - cbn [canPay appendRow]. destruct (fullAt Q);[intros (_ & _ & E & _) _;exact E|discriminate 2].
 - cbn [canPay appendRow]. destruct (fullAt Q);[|discriminate 2].
   intros (_ & _ & C) E. exact (IH f _ _ _ C E).
Qed.
Lemma first_append d ds e m s Q :
 appendRow (d::ds) e (Stamp m (length ds) s) Q=extra (d::ds) e m Q.
Proof.
 revert d m Q. induction ds as [|f ds IH];intros d m Q;[reflexivity|].
 cbn [length appendRow extra]. rewrite age_lower.
 destruct (fullAt Q);[exact (IH f (older m) _)|reflexivity].
Qed.
Definition delayed A b m s := Stamp (established A 1 b) (S m) s.
Theorem delayed_requests d f ds e A b s Q :
 let h:=length (d::f::ds) in let z:=delayed A b (length ds) s in
 16*b<=Q -> (appendRow (d::f::ds) e z Q=[e] <-> exists k,Q=request_time h b k).
Proof.
 intros h z L. unfold z,delayed. change (S (length ds)) with (length (f::ds)).
 rewrite first_append. exact (requests d f ds e A b Q L).
Qed.
Lemma four_floor n : 0<n -> (4*n-1)/4=n-1.
Proof.
 intro H. replace (4*n-1) with (3+(n-1)*4) by lia.
 rewrite Nat.div_add by lia. reflexivity.
Qed.
Lemma created_time m s k :
 final_age m (Stamp created m s) (S k*4^(S m)-1)=S k-s.
Proof.
 induction m as [|m IH].
 - change (age (Stamp created 0 s) (S k*4-1+1)=S k-s).
   unfold age. replace (S k*4-1+1) with (S k*4) by lia. rewrite Nat.div_mul by lia. reflexivity.
 - cbn [final_age]. rewrite age_lower. unfold upperTime.
   change (omitted created) with 0. rewrite Nat.sub_0_r.
   replace (S k*4^S (S m)) with (4*(S k*4^S m)) by (rewrite (Nat.pow_succ_r' 4 (S m));ring).
   rewrite four_floor;[exact IH|]. apply Nat.mul_pos_pos;[lia|].
   pose proof (Nat.pow_nonzero 4 (S m) ltac:(lia)). lia.
Qed.
Lemma request_date A b m s k :
 final_age (S m) (delayed A b m s) (request_time (S (S m)) b k)=S k-s.
Proof.
 assert (P:0<S k*4^m).
 { apply Nat.mul_pos_pos;[lia|]. pose proof (Nat.pow_nonzero 4 m ltac:(lia)). lia. }
 assert (E:request_time (S (S m)) b k=4*(4*(b+S k*4^m))-1).
 { unfold request_time,firstTime. rewrite !Nat.pow_succ_r'.
   replace (k*(4*(4*4^m))) with (16*(k*4^m)) by ring.
   rewrite Nat.mul_succ_l in P |- *. pose proof (Nat.pow_nonzero 4 m ltac:(lia)). lia. }
 rewrite E. unfold delayed. cbn [final_age]. rewrite age_lower.
 unfold upperTime. change (omitted (established A 1 b)) with 0.
 rewrite Nat.sub_0_r,four_floor by lia.
 change (final_age m (Stamp (established (A/4) 0 b) m s) (4*(b+S k*4^m)-1)=S k-s).
 destruct m as [|m].
 - cbn [final_age]. unfold age. replace (4*(b+S k*4^0)-1+1) with ((b+S k)*4)
    by (change (4^0) with 1;lia).
   rewrite Nat.div_mul by lia. change (lost (Stamp (established (A/4) 0 b) 0 s)) with (b+s). lia.
 - cbn [final_age]. rewrite age_lower. unfold upperTime. rewrite four_floor by lia.
   change (omitted (established (A/4) 0 b)) with b.
   replace (b+S k*4^S m-1-b) with (S k*4^S m-1) by lia. exact (created_time m s k).
Qed.
Theorem exact_request d f ds e A b s Q r top :
 let z:=delayed A b (length ds) s in 16*b<=Q ->
 canPay (d::f::ds) e z Q r top ->
 (appendRow (d::f::ds) e z Q=[e] <-> Q=request_time (length (d::f::ds)) b s).
Proof.
 intros z L P. split.
 - intro E. destruct (proj1 (delayed_requests d f ds e A b s Q L) E) as [k H].
   pose proof (age_required d (f::ds) e z Q r top P E) as F.
   unfold z in F. rewrite H in F. cbn [length] in F. rewrite request_date in F.
   replace s with k by lia. exact H.
 - intro E. apply (proj2 (delayed_requests d f ds e A b s Q L)). exists s. exact E.
Qed.
