From L3 Require lin3e255_tick lin3e257_exit lin3e257_gate lin3e257_measured lin3e41_tow lin3e504_hist lin3e505_pay lin3e525_plan lin3e540_touch.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit lin3e41_tow lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e257_measured lin3e504_hist lin3e505_pay lin3e525_plan lin3e540_touch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token exitPay outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e504_hist.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent exitPay outR.
Lemma root_out ka Q i h k m :
 exitPay ka Q m=outR (root ka i h k) (atDate ka Q) m.
Proof. unfold atDate,exitPay. rewrite <-amount_at. unfold outR.
 refine (f_equal2 (fun l c=>exitR l c (due ka Q) m)
  (_:dlam (lowD ka 3)=dlam (root ka i h k))
  (_:dkap (lowD ka 3)=dkap (root ka i h k)));reflexivity. Qed.
Local Opaque exitPay outR.
