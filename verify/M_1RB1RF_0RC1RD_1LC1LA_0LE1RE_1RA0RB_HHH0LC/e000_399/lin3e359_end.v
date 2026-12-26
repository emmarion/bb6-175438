From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e197_turn lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition end_size p := (2*p+tsize p)%nat.
Definition next_size p := (2+end_size p)%nat.
Definition afterDd q T := -32*T-48+64*p4 q.
Definition finishPay p := Z.to_nat (p4 (2*p)).
Lemma end_room p : (10<=p)%nat ->
 let q:=Z.of_nat (end_size p) in
 4*(mdZ q+1)+32*q+124<=p4 (2*p).
Proof.
 intros H q. pose proof (lin3e214_end.scale_square (2*p) ltac:(lia)) as T.
 unfold mdZ,q,end_size,tsize. repeat (rewrite ?Nat2Z.inj_succ,?Nat2Z.inj_add,?Nat2Z.inj_mul in *; progress cbn [Nat.add] in *).
 change (Z.of_nat 2) with 2 in *. change (Z.of_nat 3) with 3 in *. nia.
Qed.
Lemma regular_end p T : (10<=p)%nat -> bres T=2%nat ->
 let q:=end_size p in let z:=p4 (2*p) in
 100*z<=T<=2*p4 q-100*z ->
 vend (K1,[],q,T) true (N.of_nat (finishPay p)) =
 Some (KE,[0%nat],next_size p,afterDd q T-Z.of_nat (finishPay p)) /\
 12*Z.of_nat (next_size p)<=afterDd q T-Z.of_nat (finishPay p) /\
 afterDd q T<=p4 (S (next_size p)).
Proof.
 intros H B q z A. pose proof (end_room _ H) as R. cbv zeta in R. fold q z in R.
 pose proof (four_pos (2*p)) as P. fold z in P.
 assert (L:0<=mdZ (Z.of_nat q)) by (unfold mdZ;nia).
 assert (G:Z.of_nat (finishPay p)=z) by (unfold finishPay;fold z;lia).
 unfold next_size,afterDd. fold q. change (2+q)%nat with (S (S q)).
 rewrite base_scale,base_scale,fourS.
 split;[|lia]. unfold vend,lval. rewrite B,nat_N_Z. cbn [hv Nat.even].
 change (Z.of_nat 2) with 2.
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
