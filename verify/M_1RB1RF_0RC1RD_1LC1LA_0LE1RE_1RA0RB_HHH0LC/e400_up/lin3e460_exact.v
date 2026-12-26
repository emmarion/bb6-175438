From L3 Require lin3e459_word lin3e460_action.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e459_word lin3e460_action.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma chosen6 : chosen 6 false 24 823=place6.
Proof. unfold chosen,place6. f_equal;vm_compute;reflexivity. Qed.
Local Opaque lin3e91_chain.Fb1R lin3e451_plan.six_plan lin3e108_l1s.TrL lin3e451_pairs.residual.
