From L3 Require lin3e203_ret lin3e358_buffer lin3e359_end lin3e359_scale lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e203_ret lin3e359_end lin3e358_buffer lin3e359_scale.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 power.
Lemma power_six : (power (next_size (P0K 6))<=3*reserve6)%Z.
Proof. unfold reserve6. exact (ample _ 16411559 scale_six ltac:(discriminate)). Qed.
