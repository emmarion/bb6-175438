From BusyCoq Require Individual62.
From L3 Require lin3e107_cfold lin3e111_conv lin3e17_any lin3e608_fold lin3e82_word lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep lin3e107_cfold lin3e111_conv.
Import ListNotations.
From L3 Require Import lin3e608_fold.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e197_guard.minGap lin3e91_chain.thrD.
From L3 Require Import lin3e17_any lin3e82_word.
Local Open Scope nat_scope.
Local Opaque lin3e573_guard.nextHeight lin3e35_kap.P0K.
Lemma counter_bound s W G (n:nat) obj len k Hd q I :
 Rep s W G -> StepOKC s obj len (k,Hd,q,I) ->
 (I<=p4 (S q))%Z.
Proof.
 intros R X. destruct (X W G R 0inf n 0inf) as (Y & D & a & (_ & Len & _ & Val) & _).
 pose proof (Ew_ub Y) as B. unfold Eh in Val. rewrite Len,<-p4_eq in Val,B.
 assert (H:(0<=hv Hd)%Z) by (destruct Hd as [|h [|j tl]];cbn [hv];lia).
 pose proof (Z.mul_nonneg_nonneg _ _ H (Z.lt_le_incl _ _ (p4_pos (S q)))). lia.
Qed.
Theorem gate_counter m bare q total I src :
 foldGate m bare q total I src -> (I<=p4 (S q))%Z.
Proof.
 intros [p s W G n obj len h J R A B H U F|p s W G n obj len c r J R A B O Q C Cost F].
 - exact (counter_bound _ _ _ n _ _ _ _ _ _ A B).
 - exact (counter_bound _ _ _ n _ _ _ _ _ _ A B).
Qed.
