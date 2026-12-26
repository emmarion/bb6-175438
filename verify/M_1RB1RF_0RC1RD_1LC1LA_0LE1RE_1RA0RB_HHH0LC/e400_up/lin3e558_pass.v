From L3 Require lin3e257_div lin3e257_gate lin3e34_tr lin3e41_tow lin3e525_tick lin3e558_quiet.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e257_div lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid token lin3e505_pay.exitPay outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr lin3e558_quiet.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma carry_stock d r rs g gf w :
 enough d (lastPaid (dP d) r rs) g gf ->
 stocked (dP d) (dM d) (lvOf (dP d) (afterCarry (dP d) r rs g)::w).
Proof.
 intros (_ & _ & H & J). apply give_stock.
 change (B0of (dP d) (dM d)<=Z.of_N
   (Z.to_N (token (dP d) (lastPaid (dP d) r rs) g)-2))%Z. lia.
Qed.
