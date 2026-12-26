From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e9_unit lin3e27_geo.
Import ListNotations.
From L3 Require Import lin3e313_index lin3e318_ratio.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pass d r i :=
 (muL (dlam d)^Z.of_nat i*vL (dlam d) (dkap d) r <=?
  dlam d^Z.of_nat i*vL (dlam d) (dkap d) (AP (dP d))).
Definition safe d r i := cap d r i (AP (dP d)).
Fixpoint probe fuel d r n i :=
 match fuel with
 | O=>i
 | S a=>if (Nat.ltb i n && pass d r i)%bool then probe a d r n (S i) else i
 end.
Definition choice d r n := probe 3 d r n (first_bad d r n).
Theorem probe_spec a d r n i :
 let j:=probe a d r n i in
 (i<=n)%nat -> (forall k,(k<i)%nat -> safe d r k) ->
 ~safe d r (i+a) ->
 (i<=j<=i+a)%nat /\ (j<=n)%nat /\
 (forall k,(k<j)%nat -> safe d r k) /\ (j=n \/ ~safe d r j).
Proof.
 revert i. induction a as [|a IH];intros i j I0 A B;unfold j;cbn [probe].
 - rewrite Nat.add_0_r in B. exact (conj (conj (le_n _) (Nat.le_add_r _ _)) (conj I0 (conj A (or_intror B)))).
 - destruct (Nat.ltb i n && pass d r i)%bool eqn:H.
   + apply Bool.andb_true_iff in H. destruct H as [L C]. apply Nat.ltb_lt in L.
     unfold pass in C. apply Z.leb_le in C.
     replace (i+S a)%nat with (S i+a)%nat in B |- * by lia.
     assert (X:forall k,(k<S i)%nat -> safe d r k).
     { intros k V. destruct (Nat.eq_dec k i) as [->|N];[exact C|apply A;lia]. }
     destruct (IH (S i) L X B) as [[P Q] Y]. exact (conj (conj (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) P) Q) Y).
   + refine (conj (conj (le_n _) (Nat.le_add_r _ _)) (conj I0 (conj A _))).
     apply Bool.andb_false_iff in H. destruct H as [L|C].
     * apply Nat.ltb_ge in L. left;lia.
     * right. unfold pass in C. apply Z.leb_gt in C. exact (proj1 (Z.lt_nge _ _) C).
Qed.
