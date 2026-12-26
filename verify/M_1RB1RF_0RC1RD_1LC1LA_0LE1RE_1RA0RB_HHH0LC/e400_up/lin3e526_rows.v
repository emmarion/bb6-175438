From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e232_odd lin3e257_budget lin3e257_gate lin3e258_forecast lin3e276_stop lin3e277_balance lin3e277_rows lin3e34_tr lin3e41_tow lin3e526_child lin3e9_inv lin3r_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3e9_inv lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e41_tow lin3e257_gate lin3e257_budget.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e232_odd.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e237_amount.budget3.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e276_stop lin3e277_rows lin3e258_forecast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e276_stop lin3e277_balance lin3e277_rows.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill outR lin3e229_hit.hitValue lin3e9_unit.KR.
From L3 Require Import lin3e232_odd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3e9_inv lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Opaque outR lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e230_cost.thirdGap lin3e229_hit.hitValue lin3e237_value.price3.
From L3 Require Import lin3e526_child lin3e258_forecast.
Local Open Scope nat_scope.
Theorem scan_stop d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 (5<=P)%nat -> charged d r rs G g gf -> short_input P x g gf ->
 stops_above P r row x g gf.
Proof.
 intros row P x J B A s n Y S0 R.
 destruct (scan_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & U & Run).
 destruct B as (_ & _ & (C & _) & V).
 destruct (measured_short P x g gf u m J A C V U) as (M & L).
 destruct (stop_odd (Pnx P) u m _ (proj1 U) L) as (O & Next).
 exists Bs,u,m. refine (conj E (conj T (conj U _))).
 intros l Rt. eexists. split.
 - exact (progress_evstep_trans _ _ _ _ (Run l Rt)
     (Next (ls l (btoks Bs)) (den Rt 0inf))).
 - exact (conj O (conj M eq_refl)).
Qed.
Lemma scan_last d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in
 charged d r rs G g gf ->
 last_test d r (brief row) -> run_rows d [] row [] r.
Proof.
 intros row B [J A]. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 destruct (scan_stop d r rs G g gf J B A s n Y S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (Run l Rt) as (dst & U & V).
 exists dst. split;[exact U|].
 exists Bs,u,m. exact (conj E (conj T (conj M (conj eq_refl V)))).
Qed.
Lemma scan_lift d e ds r rs G g gf z t :
 let row:lst:=(rs,G,Some g,Some gf) in let v:=brief row in
 dP e=Pnx (dP d) -> charged d r rs G g gf -> run_rows e ds z t (forecast d r v) ->
 run_rows d (e::ds) row (z::t) r.
Proof.
 intros row v Size B N. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 set (P:=dP d) in *.
 destruct (scan_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 B))) M)
   as [A J].
 fold P in Size. fold P in A,J. rewrite <-Size in A,J.
 set (zs:=zoneT (e::ds) (z::t) []).
 specialize (Run l (runsZ (Pnx P) zs Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 fold zs in U. rewrite Size in U.
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
