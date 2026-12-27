From L3 Require Import e229_to_e549_four e232_to_e493_land e239_to_e506_start e27_to_e38_up e39_to_w08_pow e499_to_e512_hit e522_to_e566_weight
 e536_to_e564_small.
From L3 Require Import lin3e41_tow.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e281_clear lin3e551_read lin3e34_tr.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3e560_gap.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition priceField p z :=
 exists m y, visible z=(m,N.of_nat (y-2),None,None) /\ strongPrice p y.
Lemma read_cleared d row r v p :
 strongPrice p (Z.to_nat v) ->
 priceField p [lvOf (dP d) (empty_row d r row (Z.to_N v))].
Proof.
 intro B. unfold empty_row. eexists. exists (Z.to_nat v). split;[|exact B].
 rewrite visible_row. replace (N.of_nat (Z.to_nat v-2)) with (Z.to_N v-2)%N by lia. reflexivity.
Qed.
