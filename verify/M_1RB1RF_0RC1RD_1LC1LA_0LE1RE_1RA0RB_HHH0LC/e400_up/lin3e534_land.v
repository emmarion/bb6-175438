From L3 Require lin3e259_index.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
From L3 Require Import lin3e259_index.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Lemma markers_four u :
 markerAt 2 (4*u)= (2*u)%nat /\
 markerAt 2 (4*u+1)= (2*u+1)%nat /\ markerAt 2 (4*u+2)= (2*u+1)%nat /\
 markerAt 2 (4*u+3)= (2*u+2)%nat.
Proof.
 unfold markerAt. change (2-2)%nat with 0%nat. rewrite !Nat.add_0_l.
 repeat split;symmetry;[apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)|apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)];lia.
Qed.
