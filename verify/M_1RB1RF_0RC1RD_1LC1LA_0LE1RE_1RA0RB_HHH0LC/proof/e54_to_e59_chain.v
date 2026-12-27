(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure e22_to_e55_even.
From L3 Require lin3e51_wakef.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e54_endl.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e51_wakef.
Local Open Scope N_scope.
Definition fzcellsW (p : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (T1 :: tl (tl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3e0_fastphi.LpF p - 1)))))).
Lemma fzcellsW_eq p r : fzcellsW p *> r = fzB p r.
Proof.
  unfold fzcellsW, fzB, fzr. rewrite lin3e1b_fastphi2.phiFNW2_eq, lin3e0_fastphi.LpF_eq, rs_flat, Str_app_assoc. reflexivity.
Qed.
End lin3e54_endl.

Module lin3e59_chain.
Import lin3e25_body lin3e51_wakef lin3e54_endl.
Lemma Fin_fzB p r : Fin r -> Fin (fzB p r).
Proof. intro H. rewrite <- fzcellsW_eq. apply Fin_app. exact H. Qed.
End lin3e59_chain.
