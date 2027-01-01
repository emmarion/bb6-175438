(* A sweep that stops inside a word, and the cells that a register leaves when it gives up one size. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require machine_rules sweep_round sweep_tape.
Import machine_rules sweep_tape sweep_round.
Lemma c_shed : forall l r,
  l <* <[0;0] {{C}}> [1;0;0;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->*
  l <* <[1;1;1;0;1;1;0;1;1;0;0;1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Theorem shed_mid l0 n Y r :
  cfgR l0 n (T1 :: T0 :: T1 :: Y) r -[tm]->+ CBr (base (ls l0 [2; 3 + n]%nat) 2) [3] Y r.
Proof.
  apply evstep_progress.
  - pose proof (c_shed (l0 <* [1]^^n) (rs Y r)) as H.
    cbn [lpow app Str_app] in H |- *. exact H.
  - unfold cfgR, CHr, CBr. intro E. inversion E.
Qed.
