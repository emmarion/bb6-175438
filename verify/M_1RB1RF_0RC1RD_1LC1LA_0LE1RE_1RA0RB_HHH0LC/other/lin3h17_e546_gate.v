From L3 Require lin3e259_index lin3e27_geo lin3e34_tr lin3e38_fin lin3e38_k2 lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h17_e546_band.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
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
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast lin3e223_place.bigToken lin3e257_gate.outR.
From L3 Require Import lin3e38_fin.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e259_index lin3e27_geo.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e38_k2.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h17_e546_band.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Local Notation cap_last := (@lin3h17_e546_band.cap_last LINE_).
Definition rootLimit ka Q :=
 let m:=markerAt 2 Q in let V:=vL lam2 (kap2K ka) in
 (muL lam2^Z.of_nat m * (lam2^Z.of_nat Q * V (due ka 0))
     <= lam2^Z.of_nat m * V (M2K ka))%Z.
Theorem limit_iff ka Q : 6<=ka ->
 (rootLimit ka Q <-> fitsLast ka Q (markerAt 2 Q)).
Proof.
 intro K. assert (M:markerAt 2 Q<=Q) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 rewrite <-(cap_last _ _ _ K M).
 unfold capS,writes. rewrite length_map,length_seq.
 pose proof (due_mass ka Q 0 K) as E. rewrite Nat.add_0_r in E. rewrite E.
 reflexivity.
Qed.
End Line.
