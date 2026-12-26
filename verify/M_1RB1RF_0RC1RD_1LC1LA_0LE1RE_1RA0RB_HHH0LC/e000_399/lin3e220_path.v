From L3 Require lin3e212_edge lin3e212_short lin3e213_contact lin3e213_pair lin3e216_five lin3e218_return lin3e220_boundary lin3e220_branches lin3e35_kap lin3e36_res lin3e36_resK lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e35_kap lin3e36_res lin3e212_short lin3e36_resK lin3e213_pair lin3e212_edge lin3e216_five lin3e218_return lin3e220_boundary lin3e220_branches lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem positive_pair ka a v rho n l y r :
 3<=ka -> shortfall ka a v rho n ->
 let p:=countT ka in let d:=margin ka a v in let B:=total ka a v rho n in
 let dst:=hit ka a v rho n l y r in
 PairBoundary (sizeM ka) p d B (waiting ka a l) (endpart y r) dst /\
 (1<=atJ (sizeM ka) d)%N /\
 exists mid last, mergeTrace ka a v rho n l y r mid last.
Proof.
 intros K H p d B dst.
 destruct (early_contact _ _ _ _ _ l y r K H) as (_ & T & D).
 destruct (ranges ka K) as (E & P & Q).
 split;[exact T|]. split;[exact (proj1 (proj1 (select_contact _ _ _ _ _ _ _ T)) D)|].
 assert (L:(p4 (sizeM ka)-3*p4 (S (countT ka))<margin ka a v)%Z).
 { destruct H as (_ & U & _ & G & M & _).
   unfold margin,countT,sizeM. rewrite <-p4_eq in M. lia. }
 rewrite E in T,Q,P,L.
 destruct (partial_pair _ _ _ _ _ _ _ T P Q L D) as (I & m & z & R & I1 & A & Z0).
 rewrite <- E in I,Z0. exists m,z.
 exact (conj I (conj R (conj I1 (conj A Z0)))).
Qed.
Local Opaque lin3e137_cnt.cntA lin3e78_old.chk P0K.
Lemma fit12 : fitsK 5 9.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma deeper n : S (sizeM (S (S n)+2))<=depth n.
Proof. unfold depth,height. lia. Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque depth sizeM PK.
