From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3r8_sym.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition item8_eqb (x y : item8) : bool :=
  match x, y with
  | Kc b n, Kc b' n' => sym_eqb b b' && N.eqb n n'
  | Kv b v a d, Kv b' v' a' d' => sym_eqb b b' && Nat.eqb v v' && N.eqb a a' && N.eqb d d'
  | Kt v, Kt v' => Nat.eqb v v'
  | Ks v, Ks v' => Nat.eqb v v'
  | Krt v d, Krt v' d' => Nat.eqb v v' && N.eqb d d'
  | Krs v, Krs v' => Nat.eqb v v'
  | Kd v a d, Kd v' a' d' => Nat.eqb v v' && N.eqb a a' && N.eqb d d'
  | Kdl v a d, Kdl v' a' d' => Nat.eqb v v' && N.eqb a a' && N.eqb d d'
  | _, _ => false
  end.
