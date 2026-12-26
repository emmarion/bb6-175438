From L3 Require lin3e565_seed lin3e565_tail lin3e566_stream lin3e729_caller lin3e729_quiet.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e729_caller lin3e729_quiet lin3e565_seed lin3e565_tail lin3e566_stream.
Local Open Scope nat_scope.
Lemma third_len j a : a<4 -> thirdLength (thirdDate j+a)=j.
Proof.
 intro A. unfold thirdLength,thirdDate. replace (9+4*j+a-9) with (a+j*4) by lia.
 rewrite Nat.div_add by lia. rewrite (Nat.div_small a 4 A). reflexivity.
Qed.
Local Transparent returnFields.
Lemma fields_at d r j a : a<4 ->
 returnFields d r (thirdDate j+a)=advanceFields d r (thirdDate j) a (thirdDate j/2,rowGap d r j,None,None).
Proof.
 intro A. unfold returnFields. cbv zeta. rewrite (third_len j a A).
 replace (thirdDate j+a-thirdDate j) with a by lia. reflexivity.
Qed.
Theorem fields_none d r j : returnFields d r (thirdDate j)=(thirdDate j/2,rowGap d r j,None,None).
Proof.
 pose proof (fields_at d r j 0 ltac:(lia)) as H. rewrite Nat.add_0_r in H. exact H.
Qed.
