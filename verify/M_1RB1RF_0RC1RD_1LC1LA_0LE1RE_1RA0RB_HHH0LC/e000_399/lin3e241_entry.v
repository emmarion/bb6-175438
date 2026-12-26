From L3 Require lin3e201_apply lin3e201_law lin3e202_five lin3e203_parent lin3e203_ret lin3e218_space lin3e226_space lin3e234_scale lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e203_ret lin3e203_parent lin3e201_apply lin3e201_law lin3e202_five lin3e218_space lin3e226_space lin3e234_scale lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma supply_slack z V : even3 1<=z -> ample z (N.to_nat rear) -> (V<=p4 (S (sizeV (t0 1))))%Z ->
 slack z (remains (sizeV (t0 1)) V (N.to_nat rear-needed (t0 1))).
Proof.
 intros L F B. eapply slack_bound;[exact (proj1 (sizes 1))| |exact F|exact B].
 eapply Nat.le_trans;[|exact L].
 eapply Nat.le_trans;[|exact (proj1 (later_scale 1))].
 exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (proj1 (proj2 (proj2 (exit_scale 1))))).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e209_supply.tsize lin3e35_kap.PK lin3e213_pair.firstT lin3e137_cnt.cntA lin3e78_old.chk.
