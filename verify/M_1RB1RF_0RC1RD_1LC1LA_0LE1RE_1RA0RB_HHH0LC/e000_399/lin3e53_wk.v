From L3 Require lin3s13_ms48.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3s10_lm lin3e4_memo lin3e46_kern.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition wstepK (g : lmv -> bool) (c : rcfg) : option (rcfg * N) :=
  match moveG4K g c with Some (j, _) => lookM j locTabK c | None => None end.
Lemma wstepK_eq g c : wstepK g c = wstep g c.
Proof.
  unfold wstepK, wstep. rewrite moveG4K_eq.
  destruct (lin3s13_ms48.moveG4 g c) as [[j r]|]; [|reflexivity].
  exact (lookM_ext _ _ locTabK_eq j c).
Qed.
