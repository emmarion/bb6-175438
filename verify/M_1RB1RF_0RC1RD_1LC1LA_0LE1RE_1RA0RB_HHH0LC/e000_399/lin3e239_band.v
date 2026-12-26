From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e224_cross lin3e230_fire lin3e236_deposit lin3e213_train lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e238_guard lin3e238_cross lin3e40_l3 lin3e38_lvl lin3e104_cst lin3e212_cost lin3e214_ceiling lin3e212_merge lin3e221_loop lin3e225_path lin3e225_short lin3e226_train lin3e226_space lin3e233_pass lin3e233_train lin3e234_scale lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma allows_range ka r : allows3 ka r -> 0<=r /\ 4*r<=4^Z.of_nat (front3 ka).
Proof.
 intros ((_ & B & _) & C).
 unfold capS in C. cbn [length] in C. change (Z.of_nat 0) with 0 in C.
 rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 assert (D:r<=M3K ka).
 { unfold vL in C. pose proof lam3_ge. nia. }
 unfold lo3K in B. unfold M3K in D. change (PL ka 2) with (front3 ka) in D. lia.
Qed.
Lemma fourth_space n h :
 let ka:=level n in let P:=upperP ka in
 Z.of_nat h<=4*p4 (even3 n)+32*p4 P ->
 2*Z.of_nat h<=p4 (even4 ka).
Proof.
 intros ka P H.
 assert (B:(S (S (even3 n))<=even4 ka)%nat).
 { pose proof (far_scales n) as F.
   unfold even3,z3,span3,exitSize,trainExit,childP,third,even4,front3,ka,qHigh,Pnx in *.
   lia. }
 assert (A:(S (S P)<=even3 n)%nat) by (unfold P,ka,even3,z3,third,Pnx;lia).
 pose proof (compare_p4 _ _ A) as C. pose proof (compare_p4 _ _ B) as D.
 rewrite !fourS in C,D. pose proof (four_pos P). lia.
Qed.
Definition debt4 ka r h := lin3e212_merge.debit (front3 ka) r-Z.of_nat (h-4).
Lemma band4 ka r h : (3<=ka)%nat -> allows3 ka r ->
 2*Z.of_nat h<=p4 (even4 ka) ->
 p4 (even4 ka)<=2*debt4 ka r h /\ 2*debt4 ka r h<3*p4 (even4 ka).
Proof.
 intros K F H.
 destruct (allows_range _ _ F) as (L & B).
 assert (R:SzOK (front3 ka)) by exact (szPL ka 2 K).
 pose proof (merge_floor _ R _ L).
 pose proof (ceiling _ R _ ltac:(unfold front3,Pnx;lia) B).
 assert (E:even4 ka=PEof (front3 ka)) by (unfold even4,PEof;lia).
 unfold debt4,lin3e212_merge.debit. rewrite E,p4_eq in H |- *. lia.
Qed.
