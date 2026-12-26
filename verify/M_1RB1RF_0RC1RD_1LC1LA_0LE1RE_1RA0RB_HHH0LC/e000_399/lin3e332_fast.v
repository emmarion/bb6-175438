From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e83_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shift x n := if n <? 0 then 0 else Z.shiftl x n.
Lemma shift_ok x n : shift x n=x*p2 n.
Proof.
 unfold shift. rewrite p2_pow. destruct (n <? 0) eqn:H.
 - apply Z.ltb_lt in H. rewrite Z.pow_neg_r by lia. ring.
 - apply Z.ltb_ge in H. now rewrite Z.shiftl_mul_pow2.
Qed.
Definition quick ka i j :=
 let p:=pK ka in
 let u:=Z.of_nat (j-2) in
 let y:=shift (1479*cqK ka*1021^u) (4*Z.of_nat i-6-8*u) in
 p2 (4*p+9)+3*p2 (p+3) -
 (shift (15*y) (3*p+7)+shift (3*y) (2*p+5)-shift y (p+2)) +
 (320*uK ka+103+y)/5.
Lemma quick_eq ka i j : quick ka i j=tokJ ka i j.
Proof. unfold quick,tokJ,Yq,Bq. cbv zeta. rewrite !shift_ok. ring. Qed.
