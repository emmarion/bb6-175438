From L3 Require lin3e550_first lin3e565_tail lin3e572_depth lin3e572_real lin3e573_guard lin3e583_block lin3e583_depth lin3e584_plan lin3e584_row lin3e597_cut lin3e601_four lin3e617_path lin3e619_join lin3e641_early lin3e642_clock lin3e642_pay.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e565_tail lin3e572_real lin3e572_depth lin3e583_block lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e583_depth.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt.
From L3 Require Import lin3e642_pay.
Local Open Scope nat_scope.
Local Opaque visits_left.
From L3 Require Import lin3e583_block lin3e642_clock lin3e641_early lin3e601_four lin3e617_path lin3e572_real lin3e619_join.
Local Open Scope nat_scope.
Local Opaque routePaid.
Import ListNotations.
Definition frameRows k : chain :=
 [(desc (secondData k 0),base (secondData k 0));
  (desc (thirdData k 0),base (thirdData k 0));
  (profile k 0,amount k 0)].
Lemma link_paid I f g :
 routeLink I f g -> forall i,i<=limit g -> routePaid (desc f) (base f) i.
Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & T & _). exact T. Qed.
Lemma full_frame k a :
 k=a+7 -> due (frameRows k) (visits_left a).
Proof.
 intro E. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (first_links k x y (nextHeight k+3) ltac:(lia) X Y (le_n _)) as A.
 destruct (third_room k a x y E X Y) as [U V].
 change (visits_left (S (S a))<=thirdLength x) in U.
 change (visits_left (S a)<=thirdLength y) in V.
 unfold frameRows. cbn [due clockAt]. rewrite <-!last_age.
 split.
 - intros i H. exact (link_paid _ _ _ (A 0 ltac:(lia)) i (Nat.le_trans _ _ _ H U)).
 - split.
   + intros i H. exact (link_paid _ _ _ (A 1 ltac:(lia)) i (Nat.le_trans _ _ _ H V)).
   + exact (conj (fourth_routes k a E) I).
Qed.
Theorem frame_ready k a j :
 k=a+7 -> j<=visits_left a -> due (frameRows k) j.
Proof. intros E U. exact (paid_prefix _ _ _ U (full_frame _ _ E)). Qed.
