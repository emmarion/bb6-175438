From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e221_place lin3e221_full lin3e115_entry lin3e25_stop lin3e35_kap lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e326_tokens lin3e35_cst lin3e37_lean lin3e0_fastphi lin3e213_pair lin3e220_choice.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma frozen_runs ka i t w R :
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf.
Proof.
 unfold frozenM.
 pose proof (WOvR_den (sizeM ka) ((S0,N.of_nat (residueM ka i (2+t) w))::R) 0inf) as E.
 cbn [den] in E. rewrite Nat2N.id in E. eexists. symmetry. exact E.
Qed.
Lemma ample_trail ka m : 3<=ka -> sufficient ka m -> (L6K ka<=N.of_nat (m+3))%N.
Proof.
 intros K [_ H]. unfold fixedCost in H. rewrite (KR_K ka K) in H.
 rewrite LpF_eq. pose proof (LpN_lin (PK ka)). lia.
Qed.
Lemma pair_trail n N k t m l R c nn :
 let ka:=level n in let a:=basePair ka k+2 in
 let i:=i4K ka (basePair ka k) in
 fitsK ka nn -> 4<=a<=nn -> 1<=t -> valOKh ka i (t+1) ->
 PairInv n N k t (Returned m) l (den R 0inf) c ->
 (L6K ka<=N.of_nat (m+3))%N /\
 TrL ka a t (N.of_nat (m+3)) [] R (pending ka N k l) c.
Proof.
 intros ka a i F A B V (_ & _ & T & M & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 split;[exact (ample_trail _ _ K M)|].
 pose proof (proj2 T (t+1) ltac:(lia)) as H.
 pose proof (truncated_walk ka nn a t (N.of_nat (m+3)) R (pending ka N k l) K F A B) as L.
 cbv zeta in L. replace (i0K ka+(a-2)) with i in L by (unfold i,i4K,a;lia).
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in L by lia.
 exact (L V H).
Qed.
