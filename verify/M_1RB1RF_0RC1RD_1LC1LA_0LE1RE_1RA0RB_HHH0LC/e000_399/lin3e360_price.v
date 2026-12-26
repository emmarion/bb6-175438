From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e17_law lin3e38_lvk lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e213_train lin3e360_gap lin3e360_pair lin3e89_climb lin3e115_entry lin3e360_limit lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma place_floor ka nn a :
 (3<=ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 13*p4 (baseE ka)<=2*C0K ka a.
Proof.
 intros H F A.
 destruct (pair_facts _ _ _ H F A) as (_ & _ & _ & _ & _ & M & _).
 assert (K:30*KzK ka a+13<=7*fZ ka) by (unfold fZ;lia).
 assert (S1:fZ ka * fZ ka=4*p4 (baseE ka)).
 { rewrite fZ_pow by exact H. rewrite <-Z.pow_add_r by lia. rewrite <-fourS,p4_eq.
   unfold baseE. f_equal. lia. }
 assert (P:0<=fZ ka) by (rewrite fZ_pow by exact H;apply Z.pow_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) P K) as B.
 assert (C:60*p4 (baseE ka)<=bA15 ka a).
 { unfold bA15,pZ. rewrite Z.mul_add_distr_l in B. rewrite Z.mul_assoc in B.
   rewrite (Z.mul_comm (fZ ka) 30),<-Z.mul_assoc in B.
   rewrite (Z.mul_assoc (fZ ka) 7), (Z.mul_comm (fZ ka) 7),<-Z.mul_assoc in B. lia. }
 pose proof (lin3e17_law.LpN_Z (PK ka)) as T. rewrite <-p4_eq in T.
 replace (S (PK ka)) with (baseE ka) in T by (unfold baseE,PK;lia).
 pose proof (lin3e38_lvk.p4_lin (baseE ka) ltac:(unfold baseE;unfold P0K;lia)) as L. rewrite <-p4_eq in L.
 unfold C0K.
 assert (Q:Z.of_nat (PK ka)+1=Z.of_nat (baseE ka)) by (unfold PK,baseE;lia). lia.
Qed.
Lemma no_full_place ka nn i a c y :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 birth_cost (P0K ka) c -> Z.of_nat y=sentE ka i c ->
 4*Z.of_nat (gapNext ka a y)+p4 (baseE ka)<=4*C0K ka a.
Proof.
 intros H J F A B Y. pose proof (small_token ka i c H J B).
 pose proof (place_floor _ _ _ H F A).
 pose proof (four_pos (baseE ka)).
 unfold gapNext,roomK,gZ,pZ. lia.
Qed.
