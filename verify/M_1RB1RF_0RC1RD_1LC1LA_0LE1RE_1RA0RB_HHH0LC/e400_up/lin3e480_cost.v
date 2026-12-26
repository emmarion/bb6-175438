From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e36_resK lin3e35_kap lin3e213_train lin3e210_pair lin3e89_arr lin3e89_pop lin3e109_num lin3e83_law lin3e115_entry lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_token ka nn a :
 (3<=ka)%nat -> fitsK ka nn -> (a+4<=nn)%nat ->
 0<=tok1 ka (i4K ka a)-2-roomK ka (a+2).
Proof.
 intros K F A.
 pose proof (low_room ka nn (a+2) K F ltac:(lia)) as R.
 pose proof (tok1_exact ka nn a K F ltac:(lia)) as T.
 destruct (pair_facts ka nn a K F ltac:(lia)) as (_ & _ & _ & _ & _ & M & _).
 assert (B:30*KzK ka a<=7*fZ ka) by (unfold fZ;lia).
 assert (P:16<=fZ ka) by exact (fZ_ge _ K).
 assert (Q:fZ ka=4*p4 (S (P0K ka))).
 { rewrite fZ_pow by exact K. rewrite <-fourS,p4_eq. f_equal. lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) ltac:(lia) B) as U.
 replace (fZ ka*(30*KzK ka a)) with (30*(fZ ka*KzK ka a)) in U by ring.
 replace (fZ ka*(7*fZ ka)) with (7*(fZ ka*fZ ka)) in U by ring.
 pose proof (Z.mul_le_mono_nonneg_l 16 _ (fZ ka) ltac:(lia) P).
 unfold i4K. unfold gZ,dZK,pZ in T. lia.
Qed.
