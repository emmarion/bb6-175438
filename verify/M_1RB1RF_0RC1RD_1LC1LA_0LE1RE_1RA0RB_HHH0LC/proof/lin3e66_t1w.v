From L3 Require Import r_to_t_count.
From BusyCoq Require Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round.
Import lin3r_rules lin3r_round lin3t_round.
From Coq Require Import List Arith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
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
