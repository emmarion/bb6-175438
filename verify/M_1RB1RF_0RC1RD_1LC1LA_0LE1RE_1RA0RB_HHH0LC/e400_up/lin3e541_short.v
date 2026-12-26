From L3 Require lin3e20_zone lin3e279_rows lin3e41_tow lin3e526_stop lin3e541_phase.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e279_rows lin3e526_stop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast lin3e280_gap.coin.
Local Open Scope nat_scope.
Local Opaque lin3e280_gap.coin lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e271_full.train_cost lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e541_phase.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem stop_sum d ds s ss r :
 stops d ds s ss r ->
 let z:=zoneT (d::ds) (s::ss) [] in let j:=child_size (d::ds) in
 3<=phaseSum z /\ rate (dP d)*S (phaseSum z)=3*j+5.
Proof.
 revert d s ss r. induction ds as [|a ds IH];
   intros d [[[rs G] [g|]] [gf|]] [|t ss] r H;try contradiction;try solve [destruct H as [_ F];contradiction].
 - change (3<=3 /\ rate (dP d)*4=3*S (Pnx (dP d))+5). unfold rate,Pnx. lia.
 - destruct H as (_ & E & D).
   destruct (IH a t ss _ D) as [_ J]. rewrite E,rate_next in J.
   set (u:=phaseSum (zoneT (a::ds) (t::ss) [])) in *.
   change (3<=3+4*u /\ rate (dP d)*S (3+4*u)=3*child_size (a::ds)+5).
   split;[lia|]. rewrite <-J. ring.
Qed.
