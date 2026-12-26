From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3c3_marker lin3r19_jump lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e203_ret lin3e213_pair lin3e212_edge lin3e212_place lin3e9_inv lin3e220_boundary lin3m2_ahalf lin3w_wipe.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition remain q d := Z.to_nat (-d) - cOv q.
Definition released q p d n l Xs r :=
 walkS l Xs (N.of_nat (5+n))
   (WOv q *> [S0]^^(remain q d) *> trainR (dts p) r).
Theorem full_pair q p d B l Xs r c :
 PairBoundary q p d B (ls l (btoks Xs)) r c ->
 (d+Z.of_nat (cOv q)<=0)%Z ->
 let n:=B-(cellsFN (evenF q) 0+Z.to_nat (-d)) in
 Z.of_nat (remain q d)=(-d-Z.of_nat (cOv q))%Z /\
 c -[tm]->+ released q p d n l Xs r.
Proof.
 intros H A n. destruct (select_contact _ _ _ _ _ _ _ H) as (_ & J & G & _).
 assert (I:atJ q d=0%N) by (apply J;lia).
 specialize (G I). assert (L:atH q d=Z.to_nat (-d)) by lia.
 split;[unfold remain;lia|].
 rewrite (proj2 H). unfold endAt,point,counter. rewrite I,L. fold n.
 pose proof (bc_ovf_x q 0 l (btoks Xs) n (remain q d) (trainR (dts p) r) (Lp_pos q)) as R.
 replace (usedF (FE q tE) 0 0+cOv q+remain q d) with (Z.to_nat (-d)) in R
   by (unfold usedF,remain;rewrite Nat.sub_diag;cbn [Nat.mul Nat.add];lia).
 unfold scene,evenF. change 0%N with (N.of_nat 0). rewrite phiFN_eq. cbn [phiF fst snd].
 unfold released,walkS. rewrite Nat2N.id. unfold CHr in R.
 rewrite <- (app_nil_r (repeat Tp _)),rs_repP in R. exact R.
Qed.
Lemma count_zero q s g n d :
 (s<=maxSN (evenF q))%N -> debt q s g=d -> (d<=0)%Z ->
 mass (evenF q) s n g-(cellsFN (evenF q) 0+Z.to_nat (-d))=3*N.to_nat s+n.
Proof.
 intros J D H. pose proof (used_psi (evenF q) s s (or_introl eq_refl) J (N.le_refl _)) as A.
 rewrite N.sub_diag in A. unfold psi in A. unfold mass,debt in *. lia.
Qed.
Theorem early_contact ka a v rho n l y r :
 3<=ka -> shortfall ka a v rho n ->
 let q:=sizeM ka in let p:=countT ka in let d:=margin ka a v in
 let B:=total ka a v rho n in let X:=waiting ka a l in
 let dst:=hit ka a v rho n l y r in
 merged ka a l (N.of_nat (tailgap ka a v)) (mk6 *> end_train p y r) rho n -[tm]->* dst /\
 PairBoundary q p d B X (endpart y r) dst /\ (0<d)%Z.
Proof.
 intros K H q p d B X dst. destruct (ranges ka K) as (_ & T & _).
 destruct H as (I & D & _ & _ & _ & A).
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (PEof (PK ka))-1)%N;lia).
 pose proof (signed_contact q rho (N.to_nat n) (N.to_nat (avail ka a v)) p X (endpart y r) J) as R.
 cbv zeta in R.
 replace (debt q rho (N.to_nat (avail ka a v))) with d in R by
   (unfold d,margin,debt,q,sizeM,evenF,demand in *;lia).
 unfold dst,hit. rewrite split_train by (unfold p;lia).
 destruct R as (U & V). split;[exact U|]. split;[exact V|]. unfold d,margin. lia.
Qed.
