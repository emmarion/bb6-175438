From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e212_short lin3e115_entry lin3e16_res lin3e78_old lin3e137_cnt lin3e221_place lin3e221_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition origin (irr:bool) := if irr then 1 else 0.
Definition firstIndex (irr:bool) k := 2*k+origin irr.
Definition pairBase ka irr k := firstIndex irr k-2-i0K ka.
Definition restAt ka irr N k l :=
 resN l (map (lin3e78_old.chk ka) (seq (firstIndex irr k) (N-2*k))).
Definition slot n irr k t p l r c :=
 let ka:=level n in let N:=cntA (S n) irr in
 i0K ka+2<=firstIndex irr k /\ 2*k<=N /\
 pairState ka (pairBase ka irr k) t p (restAt ka irr N k l) r c.
Lemma index_step ka irr k : i0K ka+2<=firstIndex irr k ->
 i6K ka (pairBase ka irr k)=firstIndex irr k /\
 pairBase ka irr (S k)=pairBase ka irr k+2.
Proof. unfold i6K,pairBase,firstIndex. lia. Qed.
Lemma split_at ka irr N k l : i0K ka+2<=firstIndex irr k -> 2*S k<=N ->
 restAt ka irr N k l=two_more ka (pairBase ka irr k) (restAt ka irr N (S k) l).
Proof.
 intros I H. unfold restAt,two_more. rewrite (proj1 (index_step _ _ _ I)).
 replace (N-2*k) with (S (S (N-2*S k))) by lia.
 replace (firstIndex irr (S k)) with (S (S (firstIndex irr k))) by (unfold firstIndex;lia).
 reflexivity.
Qed.
Definition relayIndex irr k i := i+16=firstIndex irr k.
