From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e116_abs lin3e214_end lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition weightV I := if Nat.eqb (bres I) 1 then 2 else 4.
Lemma pair_band q p I : enoughV q p I ->
 p4 p<=pairV q p I /\ pairV q p I+8*p4 p<=weightV I*p4 (S q).
Proof.
 intro E. split;[exact (proj2 (after_pair _ _ _ E))|].
 destruct E as (B & L & U).
 pose proof (four_pos p).
 unfold pairV,weightV,firstV,priceV. cbv zeta. rewrite !fourS in *.
 destruct (bres I) as [|[|[|d]]];cbn [Nat.eqb];lia.
Qed.
Lemma train_band q p I : (10<=p)%nat -> enoughV q p I ->
 let y:=(p+S q)%nat in let t:=trv p (pairV q p I) in
 4*p4 p<=t /\ t+4*p4 p<=weightV I*p4 y.
Proof.
 intros P E y t. destruct (pair_band _ _ _ E) as (L & U).
 pose proof (trv_formula p (pairV q p I)) as T. fold t in T.
 pose proof (four_pos p).
 pose proof (scale_square p P).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) U).
 unfold y. rewrite p4plus.
 replace (weightV I*(p4 p*p4 (S q))) with (p4 p*(weightV I*p4 (S q))) by ring.
 nia.
Qed.
Lemma clearance q p : far_scale q p ->
 let y:=Z.of_nat (p+S q) in
 4*(mdeZ y+1)+32*y+80<=2*p4 p /\
 4*(mdvZ y+1)+32*y+80<=2*p4 p.
Proof.
 intros (P & U & L) y.
 pose proof (scale_square p P).
 assert (Y:y<=4*Z.of_nat p+1) by (unfold y;lia).
 assert (Y0:0<=y) by (unfold y;lia).
 unfold mdeZ,mdvZ. split;nia.
Qed.
