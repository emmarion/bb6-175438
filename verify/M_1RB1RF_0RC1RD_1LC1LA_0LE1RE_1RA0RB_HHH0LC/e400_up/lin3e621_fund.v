From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e213_train lin3k_phi lin3e136_gap lin3e17_val lin3e107_cfold lin3e138_frz1c lin3e51_sweepv lin3e611_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e609_zero lin3e107_cons lin3e618_counter lin3e38_lvk lin3e98_frz0 lin3e609_value lin3e88_pure.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma risk_limit p q :
 10<=p -> 10<=q ->
 (Z.of_nat (24*Lp p+9*q+8)<=64*p4 (p+q) /\
 Z.of_nat (trainMass p+15)<=64*p4 (p+q) /\
 Z.of_nat (length (fz1L p (Nfz p+0)))<=64*p4 (p+q))%Z.
Proof.
 intros P Q.
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp p) as W. rewrite fourS in W.
 pose proof (mass_formula p).
 pose proof (frz_room0 p).
 assert (K:length (fz1L p 0)<=9*p+18).
 { rewrite zero_length by lia.
   destruct (rearBlock_facts p ltac:(lia)) as (_ & V & _).
   pose proof (lin3e88_pure.cellsW_le (rearBlock p)) as B. rewrite V in B. lia. }
 assert (F:length (fz1L p (Nfz p+0))=length (fz1L p 0)+Nfz p).
 { unfold fz1L. rewrite !length_app,!lin3e107_cons.len_p1. lia. }
 lia.
Qed.
Definition pricedWake q p s W G n :=
 (Z.of_nat (n+clS s W+N.to_nat G)<=128*p4 (p+q))%Z.
Lemma freeze_cap q p s W G n obj F v :
 10<=p -> 10<=q -> pricedWake q p s W G n ->
 Rep s W G -> StepOKC s obj (olen1 (OA (dtsN p) 0)) (KV,[],endSize q p,F) ->
 (Z.of_nat (S v)=Z.of_nat (n+clS s W+N.to_nat G+olen1 (OA (dtsN p) 0))+F-4*Z.of_nat (endSize q p))%Z ->
 (Z.of_nat v<=512*p4 (p+q))%Z.
Proof.
 intros P Q C R Step V.
 pose proof (counter_bound _ _ _ n _ _ _ _ _ _ R Step) as T.
 destruct (risk_limit _ _ P Q) as (_ & H & _).
 change (olen1 (OA (dtsN p) 0)) with (trainMass p+15) in V.
 unfold endSize in T. change (3+(p+q)) with (S (S (S (p+q)))) in T.
 rewrite !fourS in T. unfold pricedWake in C. lia.
Qed.
