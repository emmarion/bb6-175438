From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e530_ledger lin3e573_order lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma adjacent d r u j :
 LvD d -> j<u ->
 (valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (u-1) j)%Z.
Proof.
 intros D J. pose proof (advance_tagged (dlam d) (dkap d) r (proj1 (proj2 D)) u j J) as H.
 unfold tagged in H. replace (S u-1) with u in H by lia. exact H.
Qed.
