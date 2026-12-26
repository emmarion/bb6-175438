From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition firstOver (M:Z) (f:nat->Z) m j :=
 j<=m /\ (M<f j)%Z /\ forall i,i<j -> (f i<=M)%Z.
Lemma first_over M f m :
 (M<f m)%Z -> exists! j,firstOver M f m j.
Proof.
 intro H. assert (A:exists j,firstOver M f m j).
 { assert (B:forall n,(forall i,i<=n -> (f i<=M)%Z) \/ exists j,firstOver M f n j).
   { intro n. induction n as [|n IH].
     - destruct (Z_lt_dec M (f 0)) as [L|L].
       + right. exists 0. split;[lia|]. split;[exact L|intros;lia].
       + left. intros i I. replace i with 0 by lia. lia.
     - destruct IH as [A|[j [J F]]].
       + destruct (Z_lt_dec M (f (S n))) as [L|L].
         * right. exists (S n). split;[lia|]. split;[exact L|intros;apply A;lia].
         * left. intros i I. destruct (Nat.eq_dec i (S n)) as [->|D];[lia|apply A;lia].
       + right. exists j. split;[lia|exact F]. }
   destruct (B m) as [C|D];[specialize (C m (le_n _));lia|exact D]. }
 destruct A as (j & B & J & I). exists j. split;[exact (conj B (conj J I))|].
 intros t (_ & T & D). destruct (Nat.lt_trichotomy j t) as [L|[L|L]];[specialize (D j L)| |specialize (I t L)];lia.
Qed.
