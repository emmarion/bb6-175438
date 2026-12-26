From BusyCoq Require BB62 Helper.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e51_wakef.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition fzcellsW (p : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (T1 :: tl (tl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3e0_fastphi.LpF p - 1)))))).
Lemma fzcellsW_eq p r : fzcellsW p *> r = fzB p r.
Proof.
  unfold fzcellsW, fzB, fzr. rewrite lin3e1b_fastphi2.phiFNW2_eq, lin3e0_fastphi.LpF_eq, rs_flat, Str_app_assoc. reflexivity.
Qed.
