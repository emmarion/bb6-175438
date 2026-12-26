From L3 Require lin3e203_ret lin3e221_loop lin3e223_place lin3e227_relay lin3e233_mark lin3e255_depth lin3e279_rows lin3e366_train lin3e371_row lin3e41_tow lin3e525_bridge lin3e525_depth lin3e525_relay lin3e526_stop lin3e529_join lin3e529_rows lin3e560_gap lin3e560_limit lin3i14_e476_step lin3i14_e491_instances.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e223_place lin3e526_stop lin3e529_join.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e279_rows.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3i14_e476_step.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e525_relay lin3e525_depth lin3e529_join lin3e560_limit lin3e560_gap lin3e371_row lin3e233_mark lin3e366_train lin3e529_rows lin3e525_bridge lin3i14_e491_instances lin3e255_depth.
Local Open Scope nat_scope.
Theorem return_price depth n Fb R Q q z d ds row ss c e h bare u r :
 let k:=level n in let j:=lin3e279_rows.child_size (d::ds) in let y:=sizeD j (e-2) in
 6<=k -> 3<=depth -> q<turns depth -> roomAt n (Q+q) ->
 r=lin3e227_relay.balanceAt k (20+8*(Q+q)) (3+2*(Q+q)) ->
 bills k Q q z (zoneT (d::ds) (row::ss) []) ->
 dP d=upperP k -> stops d ds row ss r -> scales3 j (e-2) ->
 stored e h (right_at bare u) R -> (2*lin3e203_ret.power y<=Z.of_nat h)%Z ->
 freeAt n Fb R Q z c ->
 strongPrice y (Z.to_nat (fst (quote (d::ds) (row::ss) r e))).
Proof.
 intros k j y K D I M -> Pay Eq Stop Scale Store Budget F.
 pose proof (proj1 (depth_restart depth n Fb R Q q z d ds row ss c e h (right_at bare u)
    D I M Pay Eq Stop Scale Store (right_finite bare u) Budget F)) as Paid.
 exact (short_price k 1 d ds row ss _ e ltac:(lia) Eq Stop Scale Paid).
Qed.
