From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e9_unit lin3e257_gate lin3e315_prefix.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e227_upper lin3e316_place lin3e313_index lin3e318_ratio lin3e318_three lin3e318_probe lin3e318_exact.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition decision d r n :=
 let i:=first_bad d r n in let j:=choice d r n in
 (i<=j<=i+3)%nat /\ (j<=n)%nat /\ extends_to d r j /\
 (forall k, (k<=n)%nat -> (place_guard d r k <-> k=j /\ tollL (dP d)<=outR d r j)) /\
 (outR d r j<tollL (dP d) ->
   (j<i+3)%nat /\ (j=n \/ AP (dP d)<outR d r j)).
Local Opaque choice first_bad outR.
Theorem decide_place d st r :
 let n:=length (rsOf st) in
 LvD d -> InvLd d st -> Firstd d r (rsOf st) -> rapid d -> dM d<outR d r n ->
 decision d r n.
Proof.
 intros n D A F H N.
 pose proof (proj2 (proj2 (retained_first d r st 0 D A F))) as V.
 pose proof (proj1 (proj2 D)) as L.
 destruct (scan_result d st r D A F H N) as (Bound & J & P & Q & U).
 unfold decision. fold n in Bound,J,P,Q,U. set (i:=first_bad d r n) in *. set (j:=choice d r n) in *.
 assert (X:extends_to d r j).
 { destruct j as [|z];[left;reflexivity|right;exact (P z (Nat.lt_succ_diag_r _))]. }
 refine (conj Bound (conj J (conj X _))). split.
 - intros k K. split;[|intros [-> B];exact (conj X B)].
   intros [E B]. assert (Z0:k=j).
   { destruct (Nat.lt_trichotomy k j) as [T|[T|T]];[|exact T|].
     - destruct H as (_ & _ & _ & _ & Limit & _).
       pose proof (under d r k _ L (P k T)). lia.
     - destruct Q as [Eq|No];[lia|]. exfalso. apply No.
       destruct E as [Z0|Fit];[lia|].
       exact (capS_anti _ _ _ _ (Nat.pred k) j L (conj V (Z.le_refl _)) ltac:(lia) Fit). }
   subst k. exact (conj eq_refl B).
 - intro Low. split.
   + destruct (Nat.eq_dec j (i+3)) as [Eq|Ne];[rewrite Eq in Low|];lia.
   + destruct Q as [Eq|No];[left;exact Eq|]. right.
     apply Z.nle_gt. intro C. exact (No (proj2 (exact_cut d st r j _ D A F J) C)).
Qed.
