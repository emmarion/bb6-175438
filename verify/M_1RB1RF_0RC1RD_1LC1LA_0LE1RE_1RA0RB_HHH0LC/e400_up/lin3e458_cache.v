From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e83_law lin3e332_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint ladder (n:nat) (a:Z) : list Z :=
 match n with O => [] | S k => a::ladder k (1021*a) end.
Lemma ladder_nth j n a : (j<n)%nat ->
 nth j (ladder n a) 0=a*1021^Z.of_nat j.
Proof.
 revert n a. induction j as [|j IH];intros [|n] a H;try lia.
 - cbn [ladder nth]. change (Z.of_nat O) with 0. ring.
 - cbn [ladder nth]. rewrite IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Definition fastY ka n :=
 let a:=1479*cqK ka in let ys:=ladder n a in
 fun j => if Nat.ltb j n then nth j ys 0 else a*1021^Z.of_nat j.
Lemma fastY_ok ka n j : fastY ka n j = 1479*cqK ka*1021^Z.of_nat j.
Proof.
 unfold fastY. cbv zeta. destruct (Nat.ltb j n) eqn:E;[apply ladder_nth;now apply Nat.ltb_lt|reflexivity].
Qed.
Definition tokens ka n :=
 let ys:=fastY ka n in let p:=pK ka in
 let c:=p2 (4*p+9)+3*p2 (p+3) in
 fun i j =>
 let u:=(j-2)%nat in
 let y:=shift (ys u) (4*Z.of_nat i-6-8*Z.of_nat u) in
 c-(shift (15*y) (3*p+7)+shift (3*y) (2*p+5)-shift y (p+2))+
 (320*uK ka+103+y)/5.
Lemma tokens_ok ka n i j : tokens ka n i j=quick ka i j.
Proof. unfold tokens. cbv zeta. rewrite fastY_ok. reflexivity. Qed.
