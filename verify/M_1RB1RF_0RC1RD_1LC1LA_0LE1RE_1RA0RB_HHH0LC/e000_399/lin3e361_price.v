From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e21_res lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e36_resK lin3e89_arr lin3e213_train lin3e89_climb lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma step_k ka a : (3<=ka)%nat -> 4*KzK ka a<=KzK ka (S a).
Proof.
 intro H. pose proof (gk_GK ka H (i0K ka+a) 1) as A. cbn [gk] in A.
 replace (i0K ka+a+1)%nat with (i0K ka+S a)%nat in A by lia.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A. unfold KzK,dZK,pZ,gZ. lia.
Qed.
Lemma head_price ka nn a :
 (3<=ka)%nat -> fitsK ka nn -> (a+4<=nn)%nat ->
 23*p4 (2*P0K ka+3)<=4*(bA15 ka a/15).
Proof.
 intros H F A.
 destruct (pair_facts ka nn (S (S a)) H F ltac:(lia)) as (_ & _ & _ & _ & _ & M & _).
 pose proof (step_k ka a H). pose proof (step_k ka (S a) H).
 assert (K:16*(30*KzK ka a)<=7*fZ ka) by (unfold fZ;pose proof (Z.square_nonneg (wZ ka));unfold Z.square in *;lia).
 assert (S1:fZ ka * fZ ka=4*p4 (2*P0K ka+3)).
 { rewrite fZ_pow by exact H. rewrite <-Z.pow_add_r by lia. rewrite <-fourS,p4_eq.
   f_equal. lia. }
 assert (P:0<=fZ ka) by (rewrite fZ_pow by exact H;apply Z.pow_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) P K) as B.
 rewrite Z.mul_assoc,(Z.mul_comm (fZ ka) 16),<-Z.mul_assoc in B.
 rewrite (Z.mul_assoc (fZ ka) 30), (Z.mul_comm (fZ ka) 30),<-Z.mul_assoc in B.
 rewrite (Z.mul_assoc (fZ ka) 7),(Z.mul_comm (fZ ka) 7),<-Z.mul_assoc in B.
 unfold bA15,pZ. lia.
Qed.
