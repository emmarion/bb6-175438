From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3r13_psi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3r19_jump lin3e190_merge.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cutoff F t h U :=
 (t <= maxSN F)%N /\ offset F t h = U /\
 (t = 0%N \/ (psi F (t-1) < U)%Z).
Lemma land F t h U s m b l r B : famOK F -> cutoff F t h U ->
 (s<=maxSN F)%N -> offset F s b=U -> mass F s m b=B ->
 scene F s l m b r -[tm]->* scene F t l (B-(cellsFN F t+h)) h r.
Proof.
 intros K [L [E H]] S0 P Q.
 assert (A:(t<=s)%N).
 { destruct (N.le_gt_cases t s);auto. destruct H as [H|H];[lia|].
   pose proof (psi_mono F (t-1) (t-1-s) K ltac:(lia) ltac:(lia)) as T.
   replace (t-1-(t-1-s))%N with s in T by lia. unfold offset in P. lia. }
 apply catchup;try assumption; [congruence|].
 unfold offset,psi in P,E. unfold mass in Q |- *. lia.
Qed.
Theorem converge k A q V B W n g l r t h :
 k<>KV -> data k A q V B W n g ->
 let F := normal A q (kT k) in
 cutoff F t h (V+bias A q (kT k))%Z ->
 packet k A W l n g r -[tm]->* scene F t l (B-(cellsFN F t+h)) h r.
Proof.
 intros K D F H. destruct (discard _ _ _ _ _ _ _ _ l r K D)
 as (s & m & b & OK & L & E & M & P).
 eapply evstep_trans;[exact P|]. exact (land _ _ _ _ _ _ _ _ _ _ OK H L E M).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
