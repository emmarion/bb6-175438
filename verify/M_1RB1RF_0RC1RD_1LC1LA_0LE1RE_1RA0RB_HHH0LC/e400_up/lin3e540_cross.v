From L3 Require lin3e20_zone lin3e257_budget lin3e258_forecast lin3e306_gap lin3e34_tr lin3e41_tow lin3e42_fast lin3e526_child lin3e537_cross lin3e537_drive.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e257_budget lin3e258_forecast.
Local Open Scope nat_scope.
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
Local Opaque forecast lin3e223_place.bigToken lin3e257_gate.outR.
From L3 Require Import lin3e526_child.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent forecast.
Local Open Scope nat_scope.
Local Opaque forecast.
From L3 Require Import lin3e42_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
From L3 Require Import lin3e306_gap lin3e537_cross lin3e537_drive.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent forecast.
Local Open Scope nat_scope.
Local Opaque forecast.
From L3 Require Import lin3e306_gap.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Inductive descend : nat -> list ldat -> list lst -> Z -> nat -> Z -> Z -> Prop :=
| touch w x v : RegA (dP w) -> loneAdmission w x -> short_gap (dP w) v ->
    descend (dP w) [] [] x (dP w) x v
| through w ds ss r rs G g gf C x v :
   let row:lst:=(rs,G,Some g,Some gf) in
   charged w r rs G g gf ->
   descend (Pnx (dP w)) ds ss (forecast w r (brief row)) C x v ->
   descend (dP w) (w::ds) (row::ss) r C x v.
Lemma descend_sound P ds ss r C x v :
 descend P ds ss r C x v -> drives P ds ss r C x v.
Proof.
 intro D. induction D.
 - exact (final_drive _ _ _ H H0 H1).
 - exact (lift_drive _ _ _ _ _ _ _ _ _ _ _ H IHD).
Qed.
