From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e227_start lin3e476_step lin3e514_link lin3e540_blocks lin3e540_entry lin3e540_start lin3e540_touch lin3e543_form lin3e549_bounds lin3e554_after lin3e558_chain lin3e559_bill lin3e559_prefix lin3e91_chain lin3r_rules.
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
From L3 Require Import lin3e549_bounds lin3e540_blocks lin3e540_entry lin3e540_touch lin3e540_start.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e227_start lin3e543_form.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e540_start lin3e540_blocks lin3e554_after.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e543_form lin3e476_step.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e91_chain lin3e221_loop lin3e558_chain lin3e559_bill lin3e514_link lin3e559_prefix.
Local Open Scope nat_scope.
Definition atHandoff n i src j :=
 let k:=level n in
 seedAmount k j /\ loaded k (firstToken k j) /\ openingFour k j /\
 exists z, byCall k j 0 false (jump_at k) z /\ List.tl z=firstAbove k j /\
 exists c, src -[tm]->+ c /\ stage n (Fb1R (S n)) i (callDate 0) false (jump_at k) z c.
Definition runsCalls n i src j :=
 let k:=level n in forall u b e y,
 e+3<=i -> byCall k j u b e y ->
 exists c, src -[tm]->+ c /\ stage n (Fb1R (S n)) i (callDate u) b e y c.
Lemma call_span k j u b e z :
 openingFour k j -> byCall k j u b e z ->
 afterFirst k (callDate u) z /\
 schedule k 0 (callDate u) true (firstHeight k) (zStart k j) b e z.
Proof.
 intros O T. split.
 - exists j,b,(firstReturn k j),(jump_at k),e. split;[exact O|].
   split;[unfold callDate;lia|exact T].
 - unfold openingFour in O. unfold byCall in T.
   pose proof (concat_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ O T) as D.
   replace (4+(callDate u-4)) with (callDate u) in D by (unfold callDate;lia). exact D.
Qed.
