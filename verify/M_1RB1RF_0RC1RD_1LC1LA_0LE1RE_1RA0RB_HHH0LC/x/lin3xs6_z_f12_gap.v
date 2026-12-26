(* lin3xs6_z_f12_gap: lin3f12_gap WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f12_gap. *)
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e37_lean lin3e707_cost lin3e707_token lin3e707_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3f10_train lin3xs6_z_f10_train lin3k_phi lin3e0_fastphi lin3e55_even lin3f11_walk lin3xs6_z_f11_walk lin3e93_sweep.
From L3 Require Import lin3f12_gap.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition afterM r k (b:bool) q c :=
 if b then snugR r k K1 1 q c else snugR r k KE 0 q c.
Theorem gap_trainM r k b w xs g s :
 rOK r -> 3<=k -> 65<=w -> w+length xs+1<=ceiling k ->
 Forall (broad k) xs -> broad k g -> leavingM r k b w s ->
 exists d,vtrain s (xs++[g])=Some d /\
 afterM r k b (w+length xs+1-(if b then 2 else 0)) (resM b xs g) d.
Proof.
 intros R0 K Q C B D L.
 destruct b;cbn [afterM leavingM resM] in *.
 - destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) w ltac:(lia) ltac:(unfold ceiling in C;lia)).
   destruct xs as [|x xs].
   + destruct D as (U & V).
     destruct (unwrap_r r (p4 (PK k)) 0 w s g R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
     change (snugR r k K1 1 (w-1) (4+rN g mod 2) a) in F.
     exists a. cbn [app vtrain length]. rewrite E. split;[reflexivity|].
     replace (w+0+1-2) with (w-1) by lia. exact F.
   + inversion B as [|? ? (U & V) T];subst.
     destruct (unwrap_r r (p4 (PK k)) 0 w s x R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
     change (snugR r k K1 1 (w-1) (4+rN x mod 2) a) in F.
     cbn [app vtrain length] in C |- *. rewrite E.
     destruct (broad_train_r r k K1 1 _ _ R0 K ltac:(discriminate) T D (w-1) _ _ ltac:(lia) ltac:(lia) F) as (d & Y & Z).
     replace (w+S (length xs)+1-2) with (w-1+length xs+1) by lia.
     exists d;auto.
 - destruct (broad_train_r r k KE 0 _ _ R0 K ltac:(discriminate) B D w _ _ ltac:(lia) C L) as (d & Y & Z).
   rewrite Nat.sub_0_r. exists d;auto.
Qed.
Theorem gap_six r k b w xs s :
 rOK r -> 3<=k -> 65<=w -> w+length xs+1<=ceiling k ->
 Forall (broad k) xs -> leavingM r k b w s ->
 exists d,vtrain s (xs++[N.of_nat (6*Lp (PK k))])=Some d /\
 afterM r k b (w+length xs+1-(if b then 2 else 0)) (resM b xs (L6K k)) d.
Proof.
 intros R0 K Q C B L. rewrite six_gap.
 exact (gap_trainM r k b w xs _ s R0 K Q C B (proj1 (last_gap k K)) L).
Qed.
