From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e626_clock.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e635_stream lin3e636_ports lin3e637_depth lin3e636_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shifted_date D z b j :
 length D=S (S (S z)) ->
 deepDate b (shiftedDate (visitDate D) 3) j+5+512*4^z=
 256*(4^(z+S b)*(j+4)).
Proof.
 intro L. rewrite deep_date. unfold shiftedDate,visitDate.
 pose proof (proj2 (family_clock D (parent_age 3 (4^b*(j+4)-4)+3))) as T.
 rewrite L,!Nat.pow_succ_r' in T. unfold afterDate,parent_age in *.
 rewrite Nat.pow_add_r,Nat.pow_succ_r'.
 set (a:=4^b*(j+4)-4) in *.
 assert (A:4^b*(j+4)=a+4).
 { unfold a. pose proof (Nat.pow_nonzero 4 b ltac:(lia)). nia. }
 rewrite <-!Nat.mul_assoc,A. nia.
Qed.
