From L3 Require lin3e281_clear lin3e34_tr lin3e41_tow lin3e551_read lin3e560_gap.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e281_clear lin3e551_read.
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
From L3 Require Import lin3e34_tr.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e560_gap.
Local Open Scope nat_scope.
Definition priceField p z :=
 exists m y, visible z=(m,N.of_nat (y-2),None,None) /\ strongPrice p y.
Lemma read_cleared d row r v p :
 strongPrice p (Z.to_nat v) ->
 priceField p [lvOf (dP d) (empty_row d r row (Z.to_N v))].
Proof.
 intro B. unfold empty_row. eexists. exists (Z.to_nat v). split;[|exact B].
 rewrite visible_row. replace (N.of_nat (Z.to_nat v-2)) with (Z.to_N v-2)%N by lia. reflexivity.
Qed.
