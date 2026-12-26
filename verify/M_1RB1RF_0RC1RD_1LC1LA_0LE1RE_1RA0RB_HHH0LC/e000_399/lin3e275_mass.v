From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e16_child lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e216_room lin3e38_lvl lin3e245_fire lin3e38_lvk lin3e239_cells lin3e239_charge lin3e190_merge lin3e38_sz lin3e39_sz lin3e229_hit lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma front_price ka x g rho m s inc :
 (3<=ka)%nat -> 4*x<=4^Z.of_nat (front3 ka) ->
 0<=hitValue (front3 ka) x (Z.of_N g) -> fired4 ka x g rho m s inc ->
 Z.of_N g+Z.of_N m<=4096*p4 (front3 ka+front3 ka).
Proof.
 intros K U H (_ & O & _). unfold hitValue in H.
 pose proof (proj1 (regA_PL ka 2 K)) as R. change (PL ka 2) with (front3 ka) in R.
 set (P:=front3 ka) in *. pose proof (proj2 (charge_limits _ R)) as A.
 pose proof (A_big _ R) as B. pose proof (L_A _ R) as L.
 pose proof (n_A _ R) as D. pose proof (OGPE_R _ R) as E.
 rewrite p4plus,p4_eq. set (a:=4^Z.of_nat P) in *.
 assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:128*a*x<=32*(a*a)).
 { replace (128*a*x) with (32*a*(4*x)) by ring.
   rewrite (Z.mul_assoc 32 a a). apply Z.mul_le_mono_nonneg_l;lia. }
 replace ((128*a+1)*x) with (128*a*x+x) in O by ring. lia.
Qed.
Lemma front_mass ka x g rho m s inc G :
 let q:=fourthSize ka in
 (3<=ka)%nat -> 4*x<=4^Z.of_nat (front3 ka) ->
 0<=hitValue (front3 ka) x (Z.of_N g) -> fired4 ka x g rho m s inc ->
 Z.of_N G<=p4 q ->
 Z.of_nat (mass (FO q t1) s (N.to_nat (inc+m)) (N.to_nat G))<=8192*p4 q.
Proof.
 intros q K X H F D.
 pose proof (front_price ka x g rho m s inc K X H F) as A.
 destruct F as (_ & _ & _ & B). fold q in B.
 set (P:=front3 ka) in *. set (c:=(2*P+3)%nat) in *.
 pose proof (even_cells (S c) rho) as L.
 assert (T:(P+P<=q /\ c+2<=q /\ 5<=q)%nat) by (unfold q,fourthSize,Pnx,c,P;lia).
 pose proof (compare_p4 (P+P) q ltac:(lia)).
 pose proof (compare_p4 (c+2) q ltac:(lia)) as U. rewrite p4_eq in U at 1. fold (FF c) in U.
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. lia.
Qed.
