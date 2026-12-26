From L3 Require lin3e257_budget lin3e257_forget lin3e41_cyc lin3e41_tow lin3e525_tick lin3e545_layout lin3e551_read lin3e562_exit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e545_layout lin3e41_cyc lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e257_forget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
From L3 Require Import lin3e562_exit lin3e257_budget.
Local Open Scope nat_scope.
Local Transparent lastPaid.
Lemma read_rise d P r z w :
 Rise P r z w -> P=dP d -> paidLedger d r z -> phaseR (visible w)<>0 ->
 phaseR (visible w)=S (phaseR (visible z)) /\
 visible w=localNext d r (visible z) /\ tl w=tl z.
Proof.
 intro T. destruct T as [P r L D H|f r rs G b t A B|f r rs g t A B F|
   f r rs g gf t v A B F J U];intros E [I Y] N.
 - contradiction.
 - rewrite E in Y |- *. specialize (Y rs G None b t eq_refl). unfold lastPaid in Y.
   unfold plS. rewrite !visible_row,more,Y. destruct b;repeat split.
 - rewrite E in Y |- *. specialize (Y rs (sixGap (dP d)) (Some g) None t eq_refl).
   unfold lastPaid in Y. unfold mgS. rewrite !visible_row,same,Y. repeat split.
 - contradiction.
Qed.
