From L3 Require lin3e221_loop lin3e227_start lin3e230_fire lin3e373_cost lin3e476_step lin3e506_start lin3e525_depth lin3e526_test lin3e532_budget lin3e540_entry lin3e540_touch lin3e540_visit lin3e548_count lin3e550_scale lin3e559_bill lin3e559_fund lin3e560_gap lin3e595_return lin3e595_stop lin3i14_e540_touch lin3i14_e560_power.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e230_fire lin3e548_count lin3e550_scale lin3e540_visit lin3e540_entry lin3e540_touch lin3i14_e540_touch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e227_start.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e540_visit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e476_step.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e559_bill lin3e525_depth lin3e526_test lin3e373_cost lin3e532_budget lin3e230_fire lin3e506_start lin3e559_fund lin3e595_stop lin3e595_return lin3e560_gap lin3i14_e560_power.
Local Open Scope nat_scope.
Theorem regular_priced n Fb i j c :
 let k:=level n in 7<=k -> jump_at k+3<=i -> lin3e506_start.reserve k j ->
 stage n Fb i 0 true (firstHeight k) (zStart k j) c ->
 strongPrice (jump_at k) (firstToken k j).
Proof.
 intros k K L H (R & (f & bare & u & Idx & Money & Store) & F).
 destruct (regular_inputs n j ltac:(fold k;lia) H) as (Pay & Stop).
 assert (B:firstHeight k<jump_at k) by
    exact (short_grows (lin3e230_fire.third k) (firstHeight k)).
 pose proof (proj1 (spend _ _ _ _ B L Money)) as Budget.
 assert (K6:6<=k) by lia.
 unfold firstToken,lin3e559_bill.firstValue. rewrite same_quote.
 exact (return_price 5 n Fb R 0 3 (zStart k j) (firstD k) [] (requestRow k j) [] c
   (firstHeight k) f bare u (atDate k 3) K6 ltac:(lia) ltac:(change (3<4);lia)
   (earlier_room n 3 4 ltac:(lia) (proj2 (ceiling_count n 3 K6 (safe_small k 3 K6 ltac:(lia)))))
   (same_date k) Pay eq_refl Stop
   (scales_jump k) Store Budget F).
Qed.
