From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3e36_res lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e17_law lin3e38_lvk lin3e12_place lin3e216_room lin3e213_train lin3e361_train lin3e89_climb lin3e83_law lin3e92_inv lin3e9_unit lin3e9_inv lin3e484_both lin3e484_pre lin3e212_merge lin3e219_cost lin3s3_ret lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition charge_at ka i :=
 (KR (PK ka)-4*remT ka i 2+
   (8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4))%Z.
Definition pair_paid ka i l w r :=
 walkS l [Z.to_N (tokJ ka i 2);Z.to_N (amount ka i)]
   (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Lemma long_price ka i m :
 6<=ka -> 2<=i<=2*ka -> (29*p4 (tailSize (PK ka))<=m)%Z ->
 let w:=Z.to_nat (m-1-charge_at ka i) in
 4096<=Z.to_nat m /\ (Z.of_nat (Z.to_nat m)-1=charge_at ka i+Z.of_nat w /\
  28*p4 (tailSize (PK ka))<=Z.of_nat w)%Z.
Proof.
 intros K J L w. pose proof (proj2 (rem_amount _ _ K J)) as [R _].
 assert (H:3<=ka) by lia.
 assert (C:(charge_at ka i<=44*p4 (PK ka))%Z).
 { pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
   rewrite <-p4_eq,fourS in U. unfold charge_at. lia. }
 pose proof (PZ ka H). pose proof (lZ ka H). set (q:=PK ka) in *.
 assert (B:10<=q) by (unfold q,PK;lia).
 pose proof (compare_p4 (S (S (S q))) (tailSize q) ltac:(unfold tailSize;lia)) as D.
 rewrite !fourS in D. pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold w. lia.
Qed.
Theorem pay_child ka i l m w r :
 6<=ka -> 2<=i<=2*ka -> LandP (PK ka) (Z.to_N (remT ka i 2)) ->
 4096<=m -> (Z.of_nat m-1=charge_at ka i+Z.of_nat w)%Z ->
 before_child ka i l ([S0]^^(m+3) *> r) -[tm]->+ pair_paid ka i l w r.
Proof.
 intros K J D M W.
 set (P:=PK ka) in *. set (z:=Z.to_N (remT ka i 2)) in *.
 assert (B:1<=P) by (unfold P,PK;lia).
 destruct (e9_child P B z D) as (S1 & _ & Tok & Val & Run).
 pose proof (rem_amount ka i K J) as (E & R). destruct R as (L & _).
 fold P in L,E. rewrite <-(KR_KU P B) in Tok.
 assert (Ez:Z.of_N z=remT ka i 2) by (unfold z;lia).
 set (s1:=exS P z) in *. set (n1:=exN P z) in *.
 assert (Pl:placeB P s1 (N.of_nat (m+3)-4) = Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. unfold charge_at in W. fold P in W. fold P. lia. }
 pose proof (e12_placeB P s1 n1 _ _ (ls l [2;Z.to_nat (amount ka i)]) r B Pl) as Q.
 rewrite dts_train in Q by exact B.
 specialize (Run (ls l [2;Z.to_nat (amount ka i)]) (N.of_nat (m+3)) r ltac:(lia)).
 rewrite Nat2N.id in Run.
 replace (N.to_nat z) with (Z.to_nat (remT ka i 2)) in Run by lia.
 eapply evstep_progress_trans;[exact Run|].
 unfold pair_paid,walkS,trainS. fold P. rewrite Nat2N.id.
 change (btoks [Z.to_N (tokJ ka i 2); Z.to_N (amount ka i)]) with
   ([2;N.to_nat (Z.to_N (tokJ ka i 2))]++[2;N.to_nat (Z.to_N (amount ka i))]).
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka i 2))) with
   (6+3*N.to_nat s1+N.to_nat n1) by lia.
 replace (N.to_nat (Z.to_N (amount ka i))) with (Z.to_nat (amount ka i)) by lia. exact Q.
Qed.
