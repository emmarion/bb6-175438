From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e583_pass lin3e636_ports.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition prepaid (A:visitState) : visitState :=
 fun R i t c => match i with 0=>False | S j=>A R j t c end.
Lemma earlier_actions P f g j q a p z b e w :
 (forall i,f (S i)=g i) ->
 routeActions P f (S j) q a p z b e w -> routeActions P g j q a p z b e w.
Proof.
 intro E. induction q as [|q IH] in j,a,p,z |- *;intro T;[exact T|].
 destruct T as (h & v & s & A & B).
 exists h,v,s. split;[rewrite <-E;exact A|]. exact (IH _ _ _ _ B).
Qed.
Theorem prepaid_visits n D Q P f g m A :
 (forall i,f (S i)=g i) -> visits n D Q P g m A ->
 visits n D (fun i=>Q (i-1)) P f (S m) (prepaid A).
Proof.
 intros E (Flat & Short & Mark & Visit).
 split.
 - intros R [|j] t c q a p w M H T Run;[contradiction|].
   exact (Flat R j t c q a p w ltac:(lia) H T
      (earlier_actions P f g j q a p t a p w E Run)).
 - split.
   + intros R [|j] t c w C h s p q M G B F T Run;[contradiction|].
     rewrite E in Run. exact (Short R j t c w C h s p ltac:(lia) G B F T Run).
   + split.
     * intros R [|j] t c w C y v s p q M B F T Run;[contradiction|].
       rewrite E in Run. exact (Mark R j t c w C y v s p ltac:(lia) B F T Run).
     * intros R [|j] t c M T;[contradiction|].
       rewrite E. replace (S j-1) with j by lia. exact (Visit R j t c ltac:(lia) T).
Qed.
