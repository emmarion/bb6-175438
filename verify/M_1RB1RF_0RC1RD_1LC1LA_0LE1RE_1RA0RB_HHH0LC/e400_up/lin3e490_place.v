From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3b1_jump lin3e35_cst.
Import ListNotations.
From L3 Require Import lin3e17_law lin3c3_marker lin3e216_room lin3e213_train lin3e89_climb lin3e83_law lin3e92_inv lin3e9_unit lin3e9_inv lin3e212_merge lin3e486_cross lin3e20_zone lin3s3_ret lin3e12_place lin3e17_val lin3e486_land lin3e490_extra lin3e490_carry lin3e223_token lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma room_three ka i k :
 (6<=ka)%nat -> (10<=i<=2*ka)%nat -> 3*p4 (upperP ka)<=Z.of_nat (k+2) ->
 let w:=lowerGap ka i 1 (N.of_nat (k+2)) in
 (4096<=k)%nat /\ 2*p4 (upperP ka)<=Z.of_nat w /\
 Z.of_nat k-4=KR (PK ka)-4*remT ka i 3+
 (8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4)+Z.of_nat w.
Proof.
 intros K J Y w.
 destruct (proj2 (rem_amount3 ka i K ltac:(lia))) as (T & _).
 pose proof (compare_p4 (S (S (S (PK ka)))) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 rewrite !fourS in U. pose proof (lin3e17_law.LpN_Z (PK ka)) as L.
 rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as G.
 change (4096<=p4 (upperP ka)) in G.
 unfold w,lowerGap. change (2+1)%nat with 3%nat. rewrite KR_K by lia. lia.
Qed.
Definition three_paid ka j l w r :=
 walkS l (Z.to_N (tokJ ka j 3)::kept_at ka j) (N.of_nat (6*Lp (PK ka)+2))
   (trainS (PK ka) (N.of_nat w) r).
Theorem place_three ka i l k r :
 (6<=ka)%nat -> (8<=i)%nat -> (i+2<=2*ka)%nat ->
 3*p4 (upperP ka)<=Z.of_nat (k+2) ->
 let j:=(i+2)%nat in let w:=lowerGap ka j 1 (N.of_nat (k+2)) in
 2*p4 (upperP ka)<=Z.of_nat w /\
 after_train_in ka i l k r -[tm]->+ three_paid ka j l w (mk6 *> r).
Proof.
 intros K I J V j w.
 destruct (room_three ka j k K ltac:(unfold j;lia) V) as (B & W & Eq).
 split;[exact W|].
 destruct (cross_extra ka i l k r K I J B) as (A & S1 & E & D & Run).
 fold j in A,S1,E,D,Run. set (P:=PK ka) in *.
 set (s:=exS P (Z.to_N (remT ka j 3))) in *.
 set (n:=exN P (Z.to_N (remT ka j 3))) in *.
 fold w in Eq.
 assert (H:(1<=P)%nat) by (unfold P,PK;lia).
 assert (Pl:placeB P s (N.of_nat k-4) = Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. fold P. lia. }
 pose proof (e12_placeB P s n _ _ (ls l (btoks (kept_at ka j))) (mk6 *> r) H Pl) as Q.
 rewrite dts_train in Q by exact H.
 eapply progress_trans;[exact Run|].
 pose proof (proj1 (rem_amount3 ka j K ltac:(unfold j;lia))) as M. fold P in M.
 unfold three_paid,walkS,trainS. fold P. rewrite Nat2N.id.
 change (btoks (Z.to_N (tokJ ka j 3)::kept_at ka j)) with
   ([2;N.to_nat (Z.to_N (tokJ ka j 3))]%nat++btoks (kept_at ka j)).
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka j 3))) with
   (6+3*N.to_nat s+N.to_nat n)%nat by lia. exact Q.
Qed.
