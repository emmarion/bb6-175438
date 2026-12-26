From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e223_place lin3e540_touch lin3e558_action lin3e561_visit lin3e577_action lin3e578_move lin3i14_e540_touch lin3i14_e540_visit lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3i14_e540_visit lin3e540_touch lin3i14_e540_touch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3i14_e540_visit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e558_action lin3e561_visit lin3e577_action lin3e578_move.
Local Open Scope nat_scope.
Theorem wide_visit n Fb i Q a p z b e w c :
 let k:=level n in
 roomAt n Q -> e+3<=i ->
 wideAt (upperP k) (atDate k Q) a p z b e w ->
 stage n Fb i Q a p z c ->
 exists dst,c -[tm]->+ dst /\ stage n Fb i (S Q) b e w dst.
Proof.
 intros k R H [T|(-> & -> & V)].
 - exact (visit_step _ _ _ _ _ _ _ _ _ _ _ R H (proj1 (act_visit _ _ _ _ _ _ _ _ ) T)).
 - intros (A & B & C).
   rewrite (same_request k Q) in V.
   destruct (free_up n Fb A Q z w c R C V) as (s & Y & X).
   exists s. split;[exact Y|]. exists A. exact (conj B X).
Qed.
