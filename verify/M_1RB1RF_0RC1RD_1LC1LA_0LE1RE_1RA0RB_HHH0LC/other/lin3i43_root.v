From L3 Require lin3e41_tow lin3e573_order lin3e653_find lin3e659_bound lin3e716_iter lin3e9_unit.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Lemma pos_wide (d:ldat) (r:Z) u : 2<=u -> (valueAt d r u 0<=APz (dP d))%Z -> 0<wideMarker d r u.
Proof.
 intros U F. unfold lin3e659_bound.wideMarker.
 pose proof (lin3e653_find.boundary_spec (fun i=>(valueAt d r u i<=?APz (dP d))%Z) (u/2)) as H.
 cbv beta zeta in H. destruct H as (_ & E & _). revert E.
 generalize (lin3e653_find.boundary_at (fun i=>(valueAt d r u i<=?APz (dP d))%Z) (u/2)).
 intros b E. destruct b as [|b];[|clear;lia].
 exfalso. destruct E as [E|E].
 - assert (1<=u/2) by (apply Nat.div_le_lower_bound;clear - U;lia). clear - E H. lia.
 - apply Z.leb_gt in E. clear - E F. lia.
Qed.
Lemma saved_last (d:ldat) (r:Z) u m t : savedCount d r u m (S t)=wideMarker d r (u+t).
Proof. reflexivity. Qed.
