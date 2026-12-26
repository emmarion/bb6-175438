From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e241_size lin3e221_loop lin3e243_place lin3e245_cross lin3e245_fire lin3e246_frozen lin3e232_psi lin3e236_deposit lin3e229_hit lin3e223_place lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition front4 ka := Pnx (front3 ka).
Lemma large4 ka x g rho m s inc :
 (3<=ka)%nat -> fired4 ka x g rho m s inc ->
 2*hitValue (front3 ka) x (Z.of_N g)<=5*4^Z.of_nat (even4 ka) ->
 p4 (fourthSize ka)<=2*psi (FO (fourthSize ka) tE) s.
Proof.
 intros K (_ & _ & E & _) B.
 assert (H:(3<=front3 ka)%nat) by (unfold front3,Pnx;lia).
 pose proof (psi_lower (front3 ka) (height3 ka x-(Z.of_N g-4)) H
    ltac:(rewrite p4_eq;exact B)) as L.
 rewrite <-E in L. fold (fourthSize ka) in L. lia.
Qed.
Lemma fourth_room n x g rho m s inc :
 let ka:=level n in let a:=deposit s m inc in
 fired4 ka x g rho m s inc ->
 2*hitValue (front3 ka) x (Z.of_N g)<=5*4^Z.of_nat (even4 ka) ->
 p4 (fourthSize ka)<=2*Z.of_N (a-2) /\
 p4 (odd4 n)<=Z.of_nat (N.to_nat a) /\
 B0of (front3 ka) (M3K ka)<=Z.of_N (a-2).
Proof.
 intros ka a H B. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 pose proof (large4 _ _ _ _ _ _ _ K H B) as D.
 assert (U:p4 (fourthSize ka)<=2*Z.of_N (a-2)) by
   (unfold psi in D; unfold a,deposit,bigToken;lia).
 pose proof (separate4 n) as J. cbv zeta in J. fold ka in J. pose proof (four_pos (front3 ka)).
 assert (Y:p4 (odd4 n)<=Z.of_nat (N.to_nat a)) by lia.
 split;[exact U|]. split;[exact Y|].
 pose proof (front_room n _ Y) as F.
 replace (N.of_nat (N.to_nat a-2)) with (a-2)%N in F by lia. exact F.
Qed.
