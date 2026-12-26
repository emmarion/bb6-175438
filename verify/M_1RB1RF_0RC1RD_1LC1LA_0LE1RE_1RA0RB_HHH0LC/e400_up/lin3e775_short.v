From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e19_can lin3e22_climb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_ready lin3e772_stage.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition complete h n M Y :=
 CL n M Y /\ exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Lemma short_word W M T : (M<=W)%nat -> okW (lowW T W) -> okW (lowW T M).
Proof.
 intro L. induction L;[auto|]. intro H. exact (IHL (proj1 H)).
Qed.
Lemma narrow_last p h t W M Y m x :
 ready p h x -> BorrowStage p x t h W Y m ->
 (h<t)%nat -> (h<M<=W)%nat -> Y<p4 (S M) -> complete h h M Y.
Proof.
 intros D A J L U. pose proof D as (H & S0 & B & X & _ & Dig & _).
 destruct (borrow_word p h h x ltac:(lia) ltac:(lia) ltac:(lia) B X Dig _ _ _ _ _ A J)
    as (u & Nu & E & V).
 destruct (ready_later p h t h W Y x m D ltac:(lia) ltac:(lia)
    ltac:(destruct A as (? & ? & ? & ? & ? & ?);repeat split;assumption)) as [Mod Ok].
 assert (K:okW (lowW Y M)) by exact (short_word W M Y (proj2 L) Ok).
 destruct (lowW_hi (M-S h) (S h) Y) as [w F]. replace (M-S h+S h)%nat with M in F by lia.
 assert (R:lowW Y (S h)=[pB]++repeat pD h).
 { rewrite <-V. apply lowW_eq.
   - constructor;[reflexivity|]. apply Forall_forall. intros a H0. apply repeat_spec in H0. subst a. reflexivity.
   - cbn [length app]. rewrite repeat_length. reflexivity. }
 rewrite R in F. pose proof (NF_lowW Y M) as N0. rewrite F in N0.
 apply NF_app in N0. rewrite F in K.
 assert (Val:Tv (w++[pB]++repeat pD h)=Y).
 { rewrite <-F. pose proof (Tv_lowW Y M) as A0. rewrite Mod,N.mod_small in A0 by exact U. lia. }
 destruct h as [|r];[lia|].
 destruct (cl_C r M w (proj1 N0) K ltac:(rewrite <-F;apply lowW_length)) as [C Z].
 rewrite Val in C,Z. split;[exact C|]. exists w. rewrite Nat.sub_1_r. exact (conj (proj1 N0) Z).
Qed.
Theorem narrow_rest p h x : ready p h x ->
 forall d t n W M Y m, (n=h+d)%nat -> (1<=t)%nat -> BorrowStage p x t n W Y m ->
 (h<M<=W)%nat -> Y<p4 (S M) -> complete h n M Y.
Proof.
 intro D. pose proof D as (H & S0 & Size & Mod0 & _ & Dig & _).
 induction d as [|d IH];intros t n W M Y m E T A L U.
 - replace n with h in * by lia. pose proof (proj1 A).
   exact (narrow_last _ _ _ _ _ _ _ _ D A ltac:(lia) L U).
 - destruct n as [|n];[lia|].
   destruct (borrow_next p h h x ltac:(lia) ltac:(lia) ltac:(lia) Size Mod0 Dig t n W Y m A) as [K B].
   assert (U1:4*Y-2*p4 (S n)<p4 (S (S M))) by (rewrite (pow4_S (S M));lia).
   destruct (IH (S t) n (S W) (S M) _ _ ltac:(lia) ltac:(lia) B ltac:(lia) U1) as [C Z].
   destruct (ready_later p h t (S n) W Y x m D T ltac:(lia)
     ltac:(destruct A as (? & ? & ? & ? & ? & ?);repeat split;assumption)) as [Mod Ok].
   destruct n as [|n];[lia|]. split;[|exact Z].
   exact (conj Mod (conj U (conj (short_word W M Y (proj2 L) Ok) (conj K C)))).
Qed.
