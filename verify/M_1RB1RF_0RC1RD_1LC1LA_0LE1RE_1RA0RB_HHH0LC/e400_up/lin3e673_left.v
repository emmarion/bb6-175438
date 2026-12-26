From BusyCoq Require BB62.
From L3 Require lin3e55_chk.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e103_asc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3s3_ret lin3e13_turn.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e526_path.
Import ListNotations.
From L3 Require Import lin3e16_res lin3e96_ind lin3e76_res.
Local Open Scope nat_scope.
Lemma finite_stack l K : FinS l -> FinS (ls l K).
Proof.
 intros [L ->]. exists (lin3s3_ret.stackN (map N.of_nat K) ++ L).
 rewrite lin3s3_ret.stackN_den,map_map. f_equal.
 rewrite <-(map_id K) at 1. apply map_ext. intro a. symmetry. apply Nat2N.id.
Qed.
Lemma finite_reserve l chunks : FinS l -> FinS (resN l chunks).
Proof.
 intro H. induction chunks as [|[n W] t IH];[exact H|].
 cbn [resN]. unfold resL. apply finite_stack.
 destruct IH as [L ->]. exists ((S0,2%N)::(S1,N.of_nat n)::L).
 unfold lin3r_round.base. cbn [den]. rewrite Nat2N.id. reflexivity.
Qed.
Lemma finite_left n Fb Q : FinS (freeLeft n Fb Q).
Proof.
 assert (L:FinS (Lres (S n) Fb)).
 { unfold Lres. destruct (Nat.even (S n)).
   - unfold LOd,LO. apply finite_stack,finite_stack. exists (@nil run). reflexivity.
   - unfold LE,lin3e55_chk.LAZ. apply finite_stack,finite_stack,finite_stack.
     exists (@nil run). reflexivity. }
 unfold freeLeft. destruct (Q <? _);apply FinS_ls;apply finite_reserve;exact L.
Qed.
