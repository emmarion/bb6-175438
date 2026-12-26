From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e38_up lin3e257_gate lin3e257_budget lin3e39_link lin3e257_peak.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma input_nonneg d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> nonneg d (r,brief s).
Proof.
 intros D ((_ & _ & _ & V) & _) (_ & _ & H).
 change (Forall (fun x=> (0<=vL (dlam d) (dkap d) x)%Z) (rsOf s)) in V.
 change (0<=vL (dlam d) (dkap d) r)%Z.
 destruct (rsOf s) as [|x xs];[exact H|].
 rewrite H. change (0<=vL (dlam d) (dkap d) (scG (dlam d) (dkap d) x))%Z.
 rewrite vL_scG. apply Z.mul_nonneg_nonneg;[pose proof (proj1 (proj2 D));lia|].
 exact (Forall_inv V).
Qed.
Lemma link_exists d e ds s z t :
 ChD d e -> TInv (d::e::ds) (s::z::t) -> exists u, initialD d e s z u.
Proof.
 intros (_ & L & K & _) (_ & (u & B & H) & _).
 exists u. split;[exact B|]. unfold scaleR,scG. rewrite L,K. exact H.
Qed.
