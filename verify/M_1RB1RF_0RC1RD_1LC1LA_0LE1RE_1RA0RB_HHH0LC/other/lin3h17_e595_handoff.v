From L3 Require lin3e223_place lin3e227_room lin3e255_tick lin3e288_class lin3e34_tr lin3e38_fin lin3e42_fast lin3e514_refresh lin3h15_base lin3h15_e505_step lin3h17_base.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3e288_class.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e38_fin lin3e223_place.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr lin3e227_room lin3e514_refresh lin3h15_base lin3h15_e505_step lin3h17_base.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay.
Section Line.
Context {LINE_ : Line}.
Lemma regular_bank k v :
 7<=k -> loadedW k v -> fundsAt k 4 (refreshed 2 v).
Proof.
 intros K L. pose proof (proj2 (wide_load k v ltac:(lia) L)) as B.
 change (B0of (upperP k) (M2K k)<=Z.of_N (N.of_nat (v-2)))%Z.
 apply large_B0.
 - exact (regA_PL k 1 ltac:(lia)).
 - exact (max_width _ (root_ok k 0 0 0 ltac:(lia))).
 - lia.
Qed.
End Line.
