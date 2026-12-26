From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e617_path lin3e551_gap lin3e549_bounds lin3e565_seed.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma caller_clock ds j :
 clockAt ds j+3=4^length ds*(j+3).
Proof.
 induction ds as [|d ds IH];[cbn;lia|].
 cbn [clockAt length]. rewrite Nat.pow_succ_r',<-Nat.mul_assoc,<-IH. unfold thirdDate. lia.
Qed.
Definition afterDate ds j := S (callDate (clockAt ds (S j)-1)).
Theorem family_clock ds j :
 afterDate ds j=launch (clockAt ds (S j)) /\
 afterDate ds j+4=4^(S (length ds))*(j+4).
Proof.
 pose proof (caller_clock ds (S j)) as H. pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia)).
 unfold afterDate,launch,callDate. rewrite Nat.pow_succ_r'. replace (j+4) with (S j+3) by lia.
 rewrite <-Nat.mul_assoc,<-H. nia.
Qed.
