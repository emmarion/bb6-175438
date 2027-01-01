(* The moves of the head on a register: over a digit, a turn, a merge, the start of a round and the two tails that it only shifts. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From L3 Require machine_rules sweep_tape.
Import ListNotations.
Import machine_rules sweep_tape.
Lemma c_turn1 : forall l r, l <* <[1;1;1;0] {{B}}> [1;0;0] *> r -[tm]->* l {{C}}> [1;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_merge1 : forall l r, l <* <[0;1;1;0] {{B}}> [1;0;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_end11 : forall l r, l {{B}}> [1;1;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_end011 : forall l r, l {{B}}> [0;1;1;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;0;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Definition CBr l L R r := ls l L {{B}}> rs R r.
Definition CHr l L R r := ls l L {{C}}> [1;0] *> rs R r.
Definition cfgR l0 n X r := CHr (base l0 n) [] X r.
Inductive tailT := tE | t1 | t11 | t011 | t0011.
Definition tc (T : tailT) : list Sym :=
  match T with tE => [] | t1 => [1] | t11 => [1;1] | t011 => [0;1;1] | t0011 => [0;0;1;1] end.
Lemma st_T0r l L R r : CBr l L (T0 :: R) r -[tm]->* CBr l (2 :: L) R r.
Proof. unfold CBr. cbn [rs rc]. apply (c_sw0 (ls l L) (rs R r)). Qed.
Lemma st_T1r l L R r : CBr l L (T1 :: R) r -[tm]->* CBr l (3 :: L) R r.
Proof. unfold CBr. cbn [rs rc]. apply (c_sw1 (ls l L) (rs R r)). Qed.
(* The two moves at the end of a sweep, for every machine rule that reads i and leaves o: a digit of at least 3 turns the head, a digit 2 merges. *)
Lemma turn_by (i o : list Sym) : (forall l r, l <* <[1;1;1;0] {{B}}> i *> r -[tm]->* l {{C}}> [1;0;0;1;1;1] *> o *> r) ->
  forall l L m r, CBr l ((3 + m) :: L) [] (i *> r) -[tm]->* CHr l L (repeat Tp m ++ [T1]) (o *> r).
Proof.
  intros R l L m r. unfold CBr, CHr. rewrite rs_repP.
  eapply evstep_trans; [apply (R (ls l L <* [1]^^m) r)|apply (desc m (ls l L) ([0;1;1;1] *> o *> r))].
Qed.
Lemma merge_by (i o : list Sym) : (forall l r, l <* <[0;1;1;0] {{B}}> i *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1] *> o *> r) ->
  forall l L s r, CBr l (2 :: s :: L) [] (i *> r) -[tm]->* CBr l (3 :: S s :: L) [] (o *> r).
Proof.
  intros R l L s r. eapply evstep_trans; [apply (R (ls l L <* [1]^^s) r)|apply (c_sw1 (ls l L <* [1]^^s <* <[1;0]) (o *> r))].
Qed.
Definition st_turn_end := turn_by [0;0] [] c_turn.
Definition st_turn1 := turn_by [1;0;0] [1] c_turn1.
Definition st_merge_end := merge_by [0;0] [] c_merge.
Definition st_merge1 := merge_by [1;0;0] [1] c_merge1.
Lemma st_holer l L t R r : CHr l (t :: L) R r -[tm]->* CBr l (S t :: L) (Tp :: R) r.
Proof. unfold CHr, CBr. cbn [rs rc]. apply (c_hole (ls l L <* [1]^^t) (rs R r)). Qed.
Lemma st_gadgetr l0 n R r : cfgR l0 n (Tp :: T1 :: R) r -[tm]->+ CBr (base l0 (3 + n)) [3] R r.
Proof.
  apply evstep_progress.
  - eapply evstep_trans.
    + apply (c_gadget (l0 <* [1]^^n) (rs R r)).
    + apply (c_sw1 (l0 <* [1]^^n <* <[1;1;1;0;0]) (rs R r)).
  - unfold cfgR, CHr, CBr. intro E. inversion E.
Qed.
Lemma st_end11 l L r : CBr l L [] ([1;1;0;0;0;0] *> r) -[tm]->* CHr l L [Tp] ([0;1;1] *> r).
Proof. unfold CBr, CHr. cbn [rs rc]. apply (c_end11 (ls l L) r). Qed.
Lemma st_end011 l L r : CBr l L [] ([0;1;1;0;0;0;0] *> r) -[tm]->* CHr l L [Tp] ([0;0;1;1] *> r).
Proof. unfold CBr, CHr. cbn [rs rc]. apply (c_end011 (ls l L) r). Qed.
