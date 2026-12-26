From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_free.
Import ListNotations.
From L3 Require Import lin3e41_cyc lin3e38_up lin3e257_gate lin3e257_budget lin3e39_link.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma initial_first d e s z u :
 ChD d e -> initialD d e s z u -> Firstd e u (rsOf z).
Proof.
 intros (_ & L & K & _) (H & B).
 unfold Firstd. unfold scaleR,scG in B. rewrite L,K in B |- *.
 exact (linkD_first (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d)
   (dh e) (dc e) (dlo e) s u (rsOf z) H B).
Qed.
Lemma slot_initial d e s z r u :
 initialD d e s z u -> Firstd d r (rsOf s) -> roomR d r (length (rsOf s)) ->
 hasSpace s -> initialD d e (slot d r s) z u.
Proof.
 intros (H & U) F B S0a. split;[|exact U].
 destruct s as [[[rs G] [g|]] [b|]];[contradiction|..].
 - exact (linkD_merge _ _ _ _ _ _ _ _ _ _ rs G g u r H F B).
 - exact (linkD_place2 _ _ _ _ _ _ _ _ _ _ rs G b u r H F B).
 - exact (linkD_place0 _ _ _ _ _ _ _ _ _ _ rs G u r H F B).
Qed.
