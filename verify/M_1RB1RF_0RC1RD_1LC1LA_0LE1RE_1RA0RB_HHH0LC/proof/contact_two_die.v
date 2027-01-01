(* A register whose word is used up dies at two of the marks and leaves its train and two more marks on the stack. *)
From L3 Require sweep_round.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require machine_rules sweep_tape.
Import machine_rules sweep_tape sweep_round.
From Coq Require Import List Arith Bool.
Import ListNotations.
Lemma tail_erase : forall l r, l {{B}}> [1;0] *> r -[tm]->* l <* [0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma ep_two : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;1;1;1;0;0;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;0;0;0;0;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Theorem two_die l K t r :
  cfgR (ls l K) t [Tp; T1] (tc tE *> [0]^^6 *> r) -[tm]->* CHr l K (repeat Tp t ++ [Tp; Tp; Tp; Tp; Tp; T1; T0]) (tc t1 *> r).
Proof.
  eapply evstep_trans; [exact (ep_two (ls l K <* [1]^^t) r)|].
  eapply evstep_trans; [exact (desc t (ls l K) ([0;0;0;0;0;0;1;1;1;1;1;1;1] *> r))|].
  unfold CHr. rewrite rs_repP. apply evstep_refl.
Qed.
Local Open Scope nat_scope.
