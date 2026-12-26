From L3 Require lin3e259_index lin3e695_law lin3e696_last.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e259_index lin3e695_law lin3e696_last.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt lin3e659_bound.wideMarker.
Lemma full_first k C : C mod 2=0 -> rootFull k C -> rootFirst k C.
Proof.
 intros E H. left. unfold rootFull in H. cbv zeta in H. cbv zeta.
 assert (M:markerAt 2 C=C/2).
 { unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 rewrite M in H. exact H.
Qed.
