From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e28_crit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e251_deposit lin3e272_gate lin3e229_window lin3e246_five lin3e272_suffix.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition frozenLifts n h k T :=
 forall a,(a<4)%N ->
 frozenGate n h (S h) k
   (Z.to_N ((5*T+19) mod mZ h)+a*4^N.of_nat (S h))=true.
Lemma apply_lifts n h k T Y :
 0<=Y -> frozenLifts n h k T -> Y mod mZ h=(5*T+19) mod mZ h ->
 frozenGate n h (S h) k (Z.to_N Y mod 4^N.of_nat (S (S h)))=true.
Proof.
 intros P L E.
 assert (A:(Z.to_N Y mod 4^N.of_nat (S h)=Z.to_N ((5*T+19) mod mZ h))%N).
 { rewrite <-E. unfold mZ. rewrite Z2N.inj_mod by lia.
   rewrite Z2N.inj_pow by lia. replace (Z.to_N (Z.of_nat (S h))) with (N.of_nat (S h)) by lia. reflexivity. }
 destruct (lift_digit (4^N.of_nat (S h))%N (Z.to_N Y) _ ltac:(apply N.neq_0_lt_0;apply N.pow_nonzero;lia) A)
   as (a & H & B).
 rewrite Nat2N.inj_succ,N.pow_succ_r,B by lia. exact (L a H).
Qed.
Definition contactWidth ka:=(2*S (front4 ka)+2)%nat.
Lemma width_five : N.of_nat (contactWidth 5)=2009428%N.
Proof.
 pose proof child_size5 as H. change (N.of_nat (S (front4 5))=1004713%N) in H.
 unfold contactWidth. rewrite Nat2N.inj_add,Nat2N.inj_mul,H. reflexivity.
Qed.
Lemma lifts_at_five : frozenLifts (contactWidth 5) (5+9) 0 (target 5 1).
Proof.
 intros a H. unfold frozenGate,freezeB,crB4,crB. rewrite width_five.
 assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
