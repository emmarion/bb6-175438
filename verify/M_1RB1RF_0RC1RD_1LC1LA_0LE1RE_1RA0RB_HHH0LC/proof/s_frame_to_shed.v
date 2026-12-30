(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_s3_walk r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s_frame.
Import lin3r_round lin3t_round.
(* bodyA accepts the empty word and rejects a final Tp. In particular
   it excludes a terminal [Tp;Tp] even when the full sweep reaches End. *)
Definition psweep (L : list nat) (R : list rt) : option (list nat) :=
  match sweepE L R with
  | End K => if lin3g_lang2.bodyA R then Some K else None
  | _ => None
  end.
Lemma psweep_end W : forall L K, psweep L W = Some K -> sweepE L W = End K.
Proof.
  intros L K. unfold psweep. destruct (sweepE L W); try discriminate.
  destruct (lin3g_lang2.bodyA W); congruence.
Qed.
End lin3s_frame.

Module lin3s_shed.
Import lin3r_rules lin3r_round lin3t_round.
Lemma c_shed : forall l r,
  l <* <[0;0] {{C}}> [1;0;0;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->*
  l <* <[1;1;1;0;1;1;0;1;1;0;0;1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Definition shed_base l0 n := l0 <* [1]^^(3 + n) <* [0;1;1;0].
Theorem shed_mid l0 n Y r :
  cfgR l0 n (T1 :: T0 :: T1 :: Y) r -[tm]->+ CBr (base (shed_base l0 n) 2) [3] Y r.
Proof.
  apply evstep_progress.
  - unfold cfgR, CHr, CBr, base, shed_base. cbn [rs rc ls].
    change (3 + n) with (S (S (S n))).
    pose proof (c_shed (l0 <* [1]^^n) (rs Y r)) as H.
    cbn [lpow app Str_app] in H |- *. exact H.
  - unfold cfgR, CHr, CBr. intro E. inversion E.
Qed.
End lin3s_shed.
