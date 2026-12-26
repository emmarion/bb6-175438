From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e227_relay lin3h13_zone lin3h15_e525_depth.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma bills_testsF ka q : forall Q z w a s g,
 @bills true ka Q q z w ->
 testActionsD (upperP ka) (fun J=>balanceAt ka (17+8*J) (2+2*J)) Q q a s g z a s g w.
Proof.
 induction q as [|q IH];intros Q z w a s g B.
 - cbn in B. subst w. repeat split.
 - destruct B as (t & R & B). exists a,s,g,t. split;[apply riseD;exact R|exact (IH _ _ _ _ _ _ B)].
Qed.
Lemma tests_app P fn j : forall k u a s g z b e h w b' e' h' w',
 testActionsD P fn u j a s g z b e h w -> testActionsD P fn (u+j) k b e h w b' e' h' w' ->
 testActionsD P fn u (j+k) a s g z b' e' h' w'.
Proof.
 induction j as [|j IH];intros k u a s g z b e h w b' e' h' w' T U.
 - destruct T as (-> & -> & -> & ->). rewrite Nat.add_0_r in U. exact U.
 - destruct T as (a1 & s1 & g1 & z1 & A & T). exists a1,s1,g1,z1. split;[exact A|].
   apply (IH k (S u) _ _ _ _ _ _ _ _ _ _ _ _ T). replace (S u+j) with (u+S j) by lia. exact U.
Qed.
