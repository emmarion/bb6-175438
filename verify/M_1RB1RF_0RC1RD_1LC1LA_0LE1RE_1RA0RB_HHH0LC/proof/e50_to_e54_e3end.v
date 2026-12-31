(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e17_to_e54_endl.
From L3 Require r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e58_eb.
Import lin3r_round lin3k_phi lin3e51_wakef.
Local Open Scope nat_scope.
Lemma wov_fzB p r : 1 <= p ->
  [S1;S1;S1;S1;S1;S1;S1] *> rs (enc (dg (blk (S p) (Lp (S p) - 1)) ++ [0])) r = fzB p r.
Proof.
  intro Hp. destruct (lin3c1_entry.open_word (Some r_to_t_count.lin3t_round.tE) p 0 [] Hp (Nat.le_0_l 1)) as (Y & U & A & E). rewrite !Nat.sub_0_r in A, E.
  injection A as A _. injection E as E _. rewrite <- fzr_eq in A. injection A as <-. unfold fzB. f_equal. exact (f_equal (fun w => rs w r) E).
Qed.
End lin3e58_eb.
