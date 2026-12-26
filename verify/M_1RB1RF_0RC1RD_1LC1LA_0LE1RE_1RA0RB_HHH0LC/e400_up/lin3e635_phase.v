From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e39_link lin3e549_four lin3e41_tow lin3e570_row lin3e630_odd lin3e549_field lin3e549_weight.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition anchor d r h := cycleCore d r (h-1) (h/2-1).
Lemma odd_diag d r h :
 (2<=dlam d)%Z -> 3<=h -> h mod 2=1 ->
 let x:=anchor d r h in let l:=dlam d in let c:=dkap d in
 rowPrice d r h=reG l c x /\ rowPrice d r (S h)=rbG l c x /\
 rowPrice d r (S (S h))=rcG l c x /\ rowPrice d r (h+3)=rdG l c x.
Proof.
 intros L H M x l c.
 pose proof (Nat.div_mod h 2 ltac:(lia)).
 destruct (cycle_payments l c r L (h-1) (h/2-1) ltac:(lia)) as (A & B & C & X & _).
 destruct (odd_offsets h M) as (D & E & F).
 replace (S (h-1)) with h in A,B,C,X by lia.
 replace (S (h/2-1)) with (h/2) in A,B,C,X by lia.
 unfold rowPrice. replace (h+3) with (S (S (S h))) by lia. rewrite <-D,<-E,<-F.
 exact (conj A (conj B (conj C X))).
Qed.
Lemma anchor_step d r h :
 (2<=dlam d)%Z -> 3<=h ->
 anchor d r (h+4)=nextCore d (anchor d r h).
Proof.
 intros L H. unfold anchor.
 pose proof (Nat.div_mod (h+4) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (h+4) 2 ltac:(lia)).
 pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
 replace (h+4-1) with (S (S (S (S (h-1))))) by lia.
 replace ((h+4)/2-1) with (S (S (h/2-1))) by lia.
 exact (proj2 (proj2 (proj2 (fields_cycle d r (h-1) (h/2-1) 0%N L ltac:(lia))))).
Qed.
