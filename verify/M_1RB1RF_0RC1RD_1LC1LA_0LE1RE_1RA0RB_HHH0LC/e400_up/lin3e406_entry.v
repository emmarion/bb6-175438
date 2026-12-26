From L3 Require lin3e197_guard lin3e329_single lin3e395_band lin3e404_entry lin3e91_chain.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e91_chain lin3e197_guard lin3e395_band lin3e329_single lin3e404_entry.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma offset_mod m fb p total :
 total mod 4=3 -> gap_value m fb p total mod 4 =
 (minGap m+initial_width m fb+2-thrD m) mod 4.
Proof. intro E. rewrite gap_residue. lia. Qed.
Definition offset6 := (minGap 2+initial_width 2 actualFb+2-thrD 2) mod 4.
Local Opaque lin3e93_sweep.p4 minGap thrD.
