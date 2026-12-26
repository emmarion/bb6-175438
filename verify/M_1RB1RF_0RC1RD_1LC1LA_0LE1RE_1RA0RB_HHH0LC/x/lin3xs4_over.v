From BusyCoq Require BB62 TM.
From L3 Require lin3ex4_pass lin3i22_rear lin3i48_level lin3r_rules lin3v05_end lin3w48_fast lin3xe2_num lin3xh0_reg lin3xm8_reg lin3xs4_reg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
From L3 Require Import lin3xe2_num.
Local Open Scope nat_scope.
From L3 Require lin3ya3_vocab.
From L3 Require Import lin3xe2_reg lin3xh0_reg lin3xs4_reg.
(* lin3xs4_over (gen_over.py, stage lin3xs4): stored tables read by the product checker, and the product checker as a branch over ANY old checker of the merged table type lin3xh0_reg.anyLevel.
   prodOf / prodOfU only relabel: the numbers of the table are not changed. *)
Notation thirdK := lin3ya3_vocab.thirdK.
Notation secK := lin3ya3_vocab.secK.
Notation prodOf := lin3ya3_vocab.prodOf.
Notation prodOfU := lin3ya3_vocab.prodOfU.
Definition prodAny (n0 z:nat) (t:anyLevel) : bool := match t with Reg r => prodLevelT n0 z (prodOf r) | Uni r => prodLevelT n0 z (prodOfU r) | _ => false end.
Lemma route_of n0 z t : prodLevelT n0 z t=true -> level (S n0) mod 4<>0.
Proof.
 intros H E. unfold prodLevelT in H. cbv zeta in H. apply both in H. destruct H as (_ & H). apply both in H. destruct H as (H & _).
 unfold oneStop,goneStop,twoStop,m2,m3,lin3ex4_pass.stopR in H. cbv zeta in H. rewrite E in H. cbn [Nat.eqb] in H. destruct (bandK (pS t));cbn in H;discriminate H.
Qed.
Theorem any_step n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> prodAny n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. intros Start Nx H. destruct t as [r|r|r];cbn [prodAny] in H;[|discriminate H|];exact (prod_step n0 z _ src Start Nx H). Qed.
Lemma any_route n0 z t : prodAny n0 z t=true -> level (S n0) mod 4<>0.
Proof. intro H. destruct t as [r|r|r];cbn [prodAny] in H;[|discriminate H|];exact (route_of n0 z _ H). Qed.
Definition prodOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool := if prodAny n0 z t then true else old n0 z t.
Theorem prod_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (prodOver old).
Proof. intros Old n0 z t src Start Nx H M. unfold prodOver in H. destruct (prodAny n0 z t) eqn:E;[exact (any_step n0 z t src Start Nx E)|exact (Old _ _ _ src Start Nx H M)]. Qed.
Theorem prod_over_line old : lin3xm8_reg.kidSound old -> lin3xm8_reg.kidSound (prodOver old).
Proof. intros Old n0 z t src Start Nx H M. unfold prodOver in H. destruct (prodAny n0 z t) eqn:E;[destruct (any_route n0 z t E M)|exact (Old _ _ _ src Start Nx H M)]. Qed.
Theorem prod_over_keep old n0 z t : old n0 z t=true -> prodOver old n0 z t=true.
Proof. intro H. unfold prodOver. rewrite H. destruct (prodAny n0 z t);reflexivity. Qed.
Theorem prod_over_new old n0 z t : prodAny n0 z t=true -> prodOver old n0 z t=true.
Proof. intro H. unfold prodOver. rewrite H. reflexivity. Qed.
