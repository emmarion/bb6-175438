From BusyCoq Require BB62.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3e25_body lin3e52_even.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma ls_app61 l A : forall B, ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; intro B; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Lemma Fin_fzV61 P : Fin (fzV P 0inf).
Proof.
  unfold fzV. apply (Fin_app [S1;S1;S1;S1;S1;S1;S1]). rewrite rs_flat. apply Fin_app. apply Fin_app. exact (Fin_den []).
Qed.
