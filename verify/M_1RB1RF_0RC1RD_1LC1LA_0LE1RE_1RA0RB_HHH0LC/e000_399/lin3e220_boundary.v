From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3r19_jump lin3e190_merge lin3e191_boundary lin3e194_cut.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_train lin3e213_pair lin3e215_cut lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition debt q s g := (Z.of_N (usedFN (evenF q) s s)-Z.of_nat g)%Z.
Definition endAt q p d B l r :=
 point q d B l (trainR (dts p) r).
Definition PairBoundary q p d B l r c :=
 Result (evenF q) (threshold q d) B /\ c=endAt q p d B l r.
Theorem signed_contact q s n g p l r :
 (s<=maxSN (evenF q))%N ->
 let d:=debt q s g in let B:=mass (evenF q) s n g in
 let dst:=endAt q p d B l r in
 scene (evenF q) s l n g (trainR (dts p) r) -[tm]->* dst /\
 PairBoundary q p d B l r dst.
Proof.
 intros H d B dst.
 pose proof (used_psi _ _ s (or_introl eq_refl : famOK (evenF q)) H (N.le_refl _)) as X.
 rewrite N.sub_diag in X.
 assert (E:offset (evenF q) s g=threshold q d).
 { unfold threshold,d,debt,offset. lia. }
 destruct (to_boundary (evenF q) _ B _ n _ l (trainR (dts p) r)
    (or_introl eq_refl) H E eq_refl) as (Y & P).
 exact (conj P (conj Y eq_refl)).
Qed.
Theorem select_contact q p d B l r c :
 PairBoundary q p d B l r c ->
 let j:=atJ q d in let h:=atH q d in
 ((0<d)%Z <-> (1<=j)%N) /\ ((d<=0)%Z <-> j=0%N) /\
 (j=0%N -> Z.of_nat h=(-d)%Z) /\
 ((0<d)%Z -> ready q d B).
Proof.
 intros (A & _) j h. unfold Result in A. cbv zeta in A.
 replace (deficit (evenF q) (threshold q d)) with d in A
   by (unfold deficit,threshold;ring).
 destruct A as (C & M & D & T).
 change (due q j h=d) in D.
 change (mass (evenF q) j (counter q d B) h=B) in M.
 change (cutoff (evenF q) j h (threshold q d)) in C.
 destruct C as (J & _). change ((d<=0)%Z /\ j=0%N /\ Z.of_nat h=(-d)%Z \/ (0<d)%Z /\ (1<=j)%N /\ h<=3 /\ (N.of_nat h<usedFN (evenF q) j 1)%N) in T.
 destruct T as [T|T]; (split;[lia|];split;[lia|];split;[lia|];intro S1).
 - lia.
 - destruct T as (_ & P & U & V). exact (conj (conj (conj P J) (conj V D)) (conj U M)).
Qed.
Theorem partial_pair q p d B l r c :
 PairBoundary q (S p) d B l r c ->
 5<=S p -> S p+3<=q<=2*S p -> (p4 q-3*p4 (S (S p))<d)%Z ->
 (0<d)%Z ->
 PairInv q (S p) d B l r c /\
 exists mid last, c -[tm]->* mid /\
 PairInv (S q) p (advance q p d) (carry B (gap p)) l r mid /\
 mid -[tm]->* last /\ tailState q (S p) d B l r last.
Proof.
 intros A P Q H D. destruct (scale_guard _ _ _ P Q H) as (R & G).
 destruct (select_contact _ _ _ _ _ _ _ A) as (_ & _ & _ & Y).
 assert (I:PairInv q (S p) d B l r c) by exact (conj R (conj (Y D) (proj2 A))).
 exact (conj I (across_train _ _ _ _ _ _ _ I G)).
Qed.
