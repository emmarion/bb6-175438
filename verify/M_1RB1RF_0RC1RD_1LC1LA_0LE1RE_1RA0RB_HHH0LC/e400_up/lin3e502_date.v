From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e9_inv lin3e368_origin lin3e38_k2 lin3e374_dates lin3e259_block lin3e495_break lin3e227_relay.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition first_date ka := (ka-12)/8.
Lemma correct_date ka Q : first_date ka<=Q <-> ka<=19+8*Q.
Proof.
 unfold first_date. pose proof (Nat.div_mod (ka-12) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (ka-12) 8 ltac:(lia)). lia.
Qed.
Lemma dated_indices Q :
 indexB false 2 Q=12+8*S Q /\ waitB false 2 Q=1+2*S Q.
Proof. unfold indexB,waitB,origin,indexAt,waitingAt,pairsAt. lia. Qed.
Theorem class_date ka Q : 6<=ka ->
 ((remB ka false 2 Q mod mZ (ka+5)=c2K ka)%Z <-> first_date ka<=Q).
Proof.
 intro K. unfold remB,balanceAt. rewrite (proj1 (dated_indices Q)),(proj2 (dated_indices Q)).
 rewrite (relay_residue ka (S Q) ltac:(lia)),correct_date. lia.
Qed.
