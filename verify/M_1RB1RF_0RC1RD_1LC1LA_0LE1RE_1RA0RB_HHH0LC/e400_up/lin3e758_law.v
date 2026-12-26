From BusyCoq Require BB62.
From L3 Require lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e683_rank lin3e758_atom lin3e758_cash lin3e758_cost lin3e758_ice lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold lin3e126_foldz lin3e131_foldw.
Import ListNotations.
From L3 Require Import lin3e683_rank lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e758_cash lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
From L3 Require Import lin3e758_atom lin3e758_cost lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rank vmk vtrain vend vendV vfrzW lin3e133_foldv.vfrzV.
From L3 Require Import lin3e758_ice lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque cash delta expense.
Lemma object_cost s o t :
 valid s -> vobjW s o=Some t -> expense s (olenZ1 o) t.
Proof.
 intros A H. destruct o as [[hs g|p g|hs g]|hs g].
 2:exact (frozen_B_cost _ _ _ _ A H).
 all:cbn [vobjW vobjZ vobj olenZ1 olen1] in *;
     destruct (vtrain s hs) as [u|] eqn:D;[|discriminate];
     refine (plus_cost _ _ _ _ _ (train_cost _ _ _ A D) _).
 - exact (end_cost _ _ _ _ 15 (train_paid _ _ _ A D) H ltac:(lia)).
 - exact (end_cost _ _ _ _ 14 (train_paid _ _ _ A D) H ltac:(lia)).
 - exact (endV_cost _ _ _ (train_paid _ _ _ A D) H).
Qed.
Lemma item_cost s x t :
 valid s -> vitemV s x=Some t -> expense s (ilenV1 x) t.
Proof.
 intros A H. destruct x as [[o|g]|p g].
 - exact (object_cost _ _ _ A H).
 - change (vmk s g=Some t) in H. pose proof (marker_rank _ _ _ H).
   exact (atom_cost s g t 6 ltac:(lia) (marker_atom _ _ _ A H) ltac:(lia)).
 - cbn [vitemV] in H. destruct (1<=?p) eqn:L;[|discriminate].
   exact (frozen_V_cost _ _ _ _ A (proj1 (Nat.leb_le _ _) L) H).
Qed.
Local Transparent expense.
Theorem sweep_cost s xs t :
 valid s -> vsweepV s xs=Some t ->
 (Z.of_nat (ilenV xs)+delta t-delta s<=8192*(cash t-cash s))%Z.
Proof.
 change (valid s -> vsweepV s xs=Some t -> expense s (ilenV xs) t).
 induction xs as [|x xs IH] in s |- *;intros A H;cbn [vsweepV ilenV] in *.
 - injection H as <-. unfold expense. lia.
 - destruct (vitemV s x) as [u|] eqn:D;[|discriminate].
   exact (plus_cost _ _ _ _ _ (item_cost _ _ _ A D)
     (IH u (stay_valid _ _ _ _ A (vitemVC_ok _ _ _ D)) H)).
Qed.
Local Transparent cash delta.
Lemma initial_cap s : valid s -> (delta s<=4*cash s)%Z.
Proof.
 destruct s as [[[k hd] q] I]. intro V.
 pose proof (proj1 (valid_bound _ _ _ _ V)). pose proof (rank_base k hd q I).
 cbn [delta snd]. lia.
Qed.
