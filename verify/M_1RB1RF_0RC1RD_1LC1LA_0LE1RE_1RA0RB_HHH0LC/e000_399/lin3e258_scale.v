From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_free.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e27_geo lin3e38_up lin3e257_gate lin3e9_inv lin3e257_budget lin3e39_link lin3e257_link lin3e27_cert.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fixedClass d :=
 (dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0.
Lemma class_next d s r :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 hasSpace s -> roomR d r (length (rsOf s)) ->
 InvLd d (slot d r s) /\ Firstd d (scaleR d r) (rsOf (slot d r s)).
Proof.
 intros D C H F Free Cap.
 pose proof (slot_tick d [] s [] r Free Cap) as U.
 destruct (after_tick d [] s [] r _ (conj D (conj I I)) (conj H (conj I I)) F U)
   as (M & z & rest & E & Head).
 injection E as <- _. split;[exact (proj1 M)|].
 destruct F as (A & B & X). pose proof (proj1 (proj2 D)) as L.
 destruct H as ((_ & _ & _ & V) & _).
 change (Forall (fun x=>0<=vL (dlam d) (dkap d) x) (rsOf s)) in V.
 assert (N:0<=vL (dlam d) (dkap d) r).
 { destruct (rsOf s) as [|x xs];[exact X|].
   rewrite X. change (0<=vL (dlam d) (dkap d) (scG (dlam d) (dkap d) x)).
   rewrite vL_scG. apply Z.mul_nonneg_nonneg;[lia|exact (Forall_inv V)]. }
 split;[exact (res_affL _ _ _ _ _ (mZ_pos _) A C)|].
 split.
 - unfold scaleR,scG. unfold vL in N. lia.
 - destruct (rsOf (slot d r s)).
   + unfold scaleR. rewrite vL_scG. nia.
   + rewrite Head. reflexivity.
Qed.
Lemma slot_digit d s r : hasSpace s -> digit (slot d r s)=S (digit s).
Proof. destruct s as [[[rs G] [g|]] [b|]];[contradiction|..];reflexivity. Qed.
