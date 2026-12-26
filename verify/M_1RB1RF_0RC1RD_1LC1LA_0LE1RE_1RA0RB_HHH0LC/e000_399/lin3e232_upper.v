From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e20_zone lin3e216_room lin3e9_unit lin3e9_inv lin3e221_loop lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e225_short lin3e225_path lin3e226_train lin3e226_space lin3e42_fast lin3e227_upper lin3e39_sz lin3e230_cost lin3e230_tight lin3e230_fire lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cap_z x z : 0<=z -> x<=z -> Z.of_N (Z.to_N x)<=z.
Proof.
 intros A B. destruct (Z_le_dec 0 x) as [H|H];[rewrite Z2N.id by exact H;exact B|].
 assert (Z.to_N x=0%N) by lia. rewrite H0. exact A.
Qed.
Lemma frozen_upper ka y a b : (3<=ka)%nat ->
 4*a<=4^Z.of_nat (upperP ka) -> 0<=b ->
 let P:=upperP ka in
 thirdGap P (frozen P y a b)<=Z.of_nat y+32*p4 P.
Proof.
 intros K B C P. fold P in B.
 pose proof (regA_PL ka 1 K) as H. change (RegA P) in H.
 destruct (cost_child _ H) as (_ & V & _). destruct H as (R & S0a & _).
 pose proof (lvk2_K ka K) as F. fold (upperP ka) in F. fold P in F.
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
Lemma separate n :
 let e:=exitSize n in let ka:=level n in
 2*(16*p4 e+32*p4 (upperP ka))<p4 (third ka).
Proof.
 intros e ka.
 assert (J:(S (S (S e))<=third ka)%nat).
 { pose proof (far_scales n). unfold e,exitSize,trainExit,childP,third,qHigh,ka in *.
   unfold upperP,Pnx in *. lia. }
 assert (R:(S (S (upperP ka))<=e)%nat) by (unfold e,exitSize,trainExit,qHigh,ka;lia).
 pose proof (compare_p4 _ _ J) as L. pose proof (compare_p4 _ _ R) as M.
 rewrite !fourS in L. rewrite !fourS in M. pose proof (four_pos (upperP ka)). lia.
Qed.
