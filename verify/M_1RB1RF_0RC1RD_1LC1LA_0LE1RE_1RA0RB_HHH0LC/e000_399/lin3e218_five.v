From L3 Require lin3e201_apply lin3e201_law lin3e202_five lin3e203_parent lin3e203_ret lin3e209_supply lin3e211_gate lin3e212_five lin3e216_five lin3e218_pair lin3e218_return lin3e218_space lin3e35_kap lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e209_supply lin3e203_ret lin3e211_gate lin3e212_five lin3e203_parent lin3e201_apply lin3e201_law lin3e202_five lin3e216_five lin3e218_space lin3e218_return lin3e218_pair lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K lin3e213_pair.sizeM tsize PK lin3e213_pair.firstT.
Lemma ready_five v g h :
 (p4 (S (tsize (P0K 5)))<=Z.of_nat v<=3*p4 (S (tsize (P0K 5))))%Z ->
 (p4 (tsize (P0K 5))<=Z.of_nat g<=p4 (height 5))%Z ->
 slack (depth 1) h -> ready_pair 1 5 1 v g h.
Proof.
 intros B G A.
 exact (conj fit8 (conj (le_n 5) (conj gate5 (conj B (conj G A))))).
Qed.
Lemma ample_five V : (V<=p4 (S (sizeV (t0 1))))%Z ->
 slack (depth 1) (remains (sizeV (t0 1)) V (N.to_nat rear-needed (t0 1))).
Proof.
 intros H.
 exact (slack_bound (t0 1) _ _ _ (proj1 (sizes 1)) (Nat.le_add_r _ _) level_room H).
Qed.
