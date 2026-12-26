From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Ltac props := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H; destruct H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _)%Z = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _)%N = true |- _ => apply N.leb_le in H
  | H : (_ <=? _)%N = false |- _ => apply N.leb_gt in H
  end.
Ltac gifs := repeat match goal with
  | |- context [if ?c then _ else _] => let C := fresh "G" in destruct c eqn:C
  end.
Lemma p4_pos q : (0 < p4 q)%Z. Proof. rewrite p4_eq. apply Z.pow_pos_nonneg; lia. Qed.
