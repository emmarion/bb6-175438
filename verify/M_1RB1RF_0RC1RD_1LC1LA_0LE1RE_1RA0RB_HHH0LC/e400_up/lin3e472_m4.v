From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e91_chain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e96_ind lin3e472_return lin3e472_room lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition seven_tail := frozen_tail finalQ.
Definition seven_fund := (3*p4 (finalQ-17))%Z.
Definition seven_entry gd := DthAt 4 (Fb1R 4) false gd seven_tail.
Lemma seven_size : 2*P0K 7+3=N.to_nat 251217.
Proof. pose proof seven_level. lia. Qed.
