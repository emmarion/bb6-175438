From L3 Require lin3e105_skel lin3e197_guard lin3e395_band lin3e404_tail lin3e91_chain.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e91_chain lin3e197_guard lin3e395_band lin3e404_tail lin3e105_skel.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition gap_value m fb P total :=
 minGap m + (sweep_value m fb P total - thrD m).
Lemma gap_residue m fb P total :
 gap_value m fb P total mod 4 =
 (minGap m+initial_width m fb+total-1-thrD m) mod 4.
Proof.
 unfold gap_value,sweep_value. rewrite p4S'. lia.
Qed.
Local Opaque lin3e93_sweep.p4 minGap thrD.
