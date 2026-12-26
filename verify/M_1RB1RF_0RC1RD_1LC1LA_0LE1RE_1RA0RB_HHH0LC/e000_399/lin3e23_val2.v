From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e22_val2 lin3e23_seq.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Local Open Scope Z_scope.
Definition c_e2 : cst := {| cUA := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8; cUB := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc; cCA := 2192; cCB := 2192; cTA := 730; cTB := 730; cKd := 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa7d4 |}.
Definition gA_e2 : Z := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff46c.
Definition gB_e2 : Z := 7744.
Definition NA_e2 : Z := 2 ^ 487 - 2.
Definition Fb00_e2 : N := snd (fst (fst irr0_e2)).
