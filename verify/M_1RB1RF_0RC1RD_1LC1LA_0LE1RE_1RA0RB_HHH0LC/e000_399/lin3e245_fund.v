From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e27_law lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e241_size lin3e42_fast lin3e221_loop lin3e213_train lin3e216_room lin3e245_last lin3e230_cost lin3e230_tight lin3e214_end lin3e19_cert lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma reserve3 n y :
 p4 (odd4 n)<=Z.of_nat y ->
 let P:=front3 (level n) in 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y.
Proof.
 intros Y P.
 assert (Q:(S (S (S (S (S (S (S (P+P)))))))<=odd4 n)%nat).
 { pose proof (proj1 (deposit_scale n)). unfold odd4,even4,P. lia. }
 pose proof (compare_p4 _ _ Q) as H.
 rewrite !fourS,p4plus in H. pose proof (four_pos P). nia.
Qed.
Lemma frozen3_room n y a b :
 p4 (odd4 n)<=Z.of_nat y -> 0<=a -> bounded3 (level n) b ->
 let P:=front3 (level n) in
 Z.of_nat y<=2*thirdGap P (frozen P y a b).
Proof.
 intros Y A (_ & _ & D) P. fold P in D.
 assert (H:RegA P) by exact (regA_PL (level n) 2 ltac:(unfold level;lia)).
 destruct (cost_child _ H) as (_ & _ & C).
 pose proof (cost_merge _ _ H D) as M. unfold MRof in M.
 pose proof (reserve3 _ _ Y) as E. cbv zeta in E. fold P in E.
 unfold thirdGap,frozen,gz. cbv zeta.
 set (g:=Z.of_N (N.of_nat (y-2))-4+4*a-KR P-tollL P).
 pose proof (no_loss g) as G. unfold g in G.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) as J end.
 unfold g in *. lia.
Qed.
Definition funded3 ka y (st:lst) :=
 let P:=front3 ka in
 match st with (_,_,Some _,Some gf) =>
 debB (2*P+3)=true /\ 0<=U16' P /\ Z.of_nat y<=2*thirdGap P gf
 | _ => False end.
