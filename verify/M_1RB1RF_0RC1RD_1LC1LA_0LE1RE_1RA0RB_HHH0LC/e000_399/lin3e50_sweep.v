From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition rst : Type := (fam * N * N)%type.
Definition rden (st : rst) (l r : side) : Q * tape :=
  let '(Fm, s, n) := st in cfgR l (N.to_nat n) (enc (fst (phiFN Fm s))) (tc (snd (phiFN Fm s)) *> r).
