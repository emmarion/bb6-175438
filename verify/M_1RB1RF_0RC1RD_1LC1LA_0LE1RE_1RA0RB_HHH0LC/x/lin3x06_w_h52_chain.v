From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e93_sweep lin3h05_origin lin3h09_side lin3h12_route lin3h13_start lin3h15_base lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h52_chain lin3r_rules lin3x03_u_h52_chain lin3x06_base.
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
From L3 Require Import lin3e223_place lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h09_side lin3h12_route lin3h15_base lin3h16_e511_scale lin3h17_e512_turn lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h17_e546_gate lin3h18_cycle lin3h13_start.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque lin3h15_e505_pay.exitPay.
Local Opaque lin3h15_e504_hist.due.
From L3 Require Import lin3h52_chain.
Theorem root_runG n FbN tail q (fn:nat->Z) u D a p y z b e h w (mid:Q*tape) :
 let ka:=level n in
 7<=ka<=26 -> first_dateO true ka<=3 -> (0<q -> roomAtO true n (2*D+3+4*q-1)) ->
 2<=D -> @rootLimit true ka (2*(D+2*q)+3) -> @rowReady true ka D (@refund true ka (D-2)) ->
 (forall i, i<q -> fn (u+i)=@amtD true ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z b e h w ->
 (38*p4 e<=Z.of_nat y)%Z ->
 irrFar n FbN a p y tail (2*D+3) (@rowD true ka D z) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN b e h tail (2*(D+2*q)+3) (@rowD true ka (D+2*q) w) dst /\
  @rowReady true ka (D+2*q) (@refund true ka (D+2*q-2)) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat h)%Z /\ h<=y.
Proof.
 intros ka K Yg Room D2 L Y E T Res Far.
 assert (Sp:forall i, i<q -> ka+7<=@lin3h16_e511_scale.spanT true (D+2*i)).
 { intros i Hi. unfold lin3h16_e511_scale.spanT. change (@lineOg true) with 1. lia. }
 destruct (@lin3x03_u_h52_chain.root_chainD true ka q D u fn a p y z b e h w ltac:(lia) (lin3x06_base.mature_origin ka ltac:(lia)) D2 Sp L Y E T) as (A & Y2).
 destruct (scheduleY n FbN tail (4*q) (2*D+3) a p y _ b e h _ mid
     ltac:(fold ka;pose proof I;lia) ltac:(intro Hq;apply Room;lia)
     (actions_extD _ _ _ _ _ _ _ _ _ _ _ _ _ (fun i _=>due_lineT ka i) A) Res Far) as (dst & Run & Far2 & Lo & Hi).
 exists dst. split;[exact Run|]. replace (2*D+3+4*q) with (2*(D+2*q)+3) in Far2 by lia.
 exact (conj Far2 (conj Y2 (conj Lo Hi))).
Qed.
