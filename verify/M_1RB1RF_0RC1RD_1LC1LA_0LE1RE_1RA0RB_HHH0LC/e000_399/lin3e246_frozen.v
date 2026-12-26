From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e224_cross lin3e227_upper lin3e230_fire lin3e236_deposit lin3e238_cross lin3e241_size lin3e221_loop lin3e213_train lin3e216_room lin3e38_sz lin3e39_sz lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e225_path lin3e226_train lin3e226_space lin3e233_pass lin3e233_train lin3e232_upper lin3e230_cost lin3e230_tight lin3e245_fire lin3e40_l3 lin3e38_lvl lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma frozen_upper3 ka y a b : (3<=ka)%nat ->
 4*a<=4^Z.of_nat (front3 ka) -> 0<=b ->
 let P:=front3 ka in
 thirdGap P (frozen P y a b)<=Z.of_nat y+32*p4 P.
Proof.
 intros K B C P. fold P in B.
 pose proof (regA_PL ka 2 K) as H. change (RegA P) in H.
 destruct (cost_child _ H) as (_ & V & _). destruct H as (R & S0a & _).
 pose proof (lvg3_K ka K) as F. change (PL ka 2) with (front3 ka) in F. fold P in F.
 destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & D & _).
 fold (tollL P) in O,D.
 pose proof (A_big _ R) as U. pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (OGPE_R _ R) as E.
 pose proof (psiE0_R _ R S0a) as T.
 assert (G: Z.of_N (Z.to_N (gz (N.of_nat (y-2))+4*a-KR P-tollL P))<=Z.of_nat y+4^Z.of_nat P).
 { apply cap_z;unfold gz;lia. }
 assert (J:0<=128*4^Z.of_nat P*b) by (apply Z.mul_nonneg_nonneg;lia).
 rewrite p4_eq. unfold thirdGap.
 assert (M:Z.of_N (frozen P y a b)<=Z.of_nat y+32*4^Z.of_nat P).
 { unfold frozen. apply cap_z;lia. }
 lia.
Qed.
From L3 Require Import lin3e217_train lin3e218_return lin3e216_five lin3e213_pair lin3e93_sweep.
Local Open Scope Z_scope.
Lemma extra_space n : (depth n+6<=qHigh (level n))%nat.
Proof.
 destruct (older_sizes n) as (H & _). unfold depth,height in *.
 destruct (ranges (S (S n)+2) ltac:(lia)) as (_ & _ & X). unfold qHigh,level,upperP,Pnx,sizeM,PEof in *. lia.
Qed.
Lemma separate4 n :
 let e:=odd4 n in let ka:=level n in
 2*(10*p4 e+32*p4 (front3 ka))<p4 (fourthSize ka).
Proof.
 intros e ka.
 assert (J:(S (S (S e))<=fourthSize ka)%nat).
 { pose proof (extra_space n). pose proof (proj1 (exit_scale n)).
   unfold e,ka,odd4,fourthSize,even4,depositSize,z3,third,span3,exitSize,
     trainExit,childP,front3,qHigh,Pnx in *. lia. }
 assert (R:(S (S (front3 ka))<=e)%nat) by (unfold e,odd4,even4,ka;lia).
 pose proof (compare_p4 _ _ J) as L. pose proof (compare_p4 _ _ R) as M.
 rewrite !fourS in L. rewrite !fourS in M. pose proof (four_pos (front3 ka)). lia.
Qed.
