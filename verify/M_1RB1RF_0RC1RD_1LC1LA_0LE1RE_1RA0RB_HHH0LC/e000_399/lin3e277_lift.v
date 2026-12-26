From BusyCoq Require Individual62.
From L3 Require lin3e20_zone lin3e257_budget lin3e258_forecast lin3e273_local lin3e276_enter lin3e277_balance lin3e277_rows lin3e34_tr lin3e41_tow lin3e9_inv lin3r_round.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e257_budget lin3e273_local.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3e9_inv lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e276_enter lin3e258_forecast lin3e277_balance lin3e277_rows.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque forecast lin3e257_gate.outR lin3e9_unit.KR lin3e230_cost.thirdGap measured_child lin3e246_phase.stoppedOdd.
Lemma lift_stop d e ds r rs G g gf z t :
 let row:lst:=(rs,G,Some g,Some gf) in let v:=brief row in
 LvD d -> ChD d e -> InvLd d row -> Firstd d r rs ->
 payable d r v -> run_rows e ds z t (forecast d r v) ->
 run_rows d (e::ds) row (z::t) r.
Proof.
 intros row v D C H F B N. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 set (P:=dP d) in *.
 destruct (paid_child d r rs G g gf s n Y D H F B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj1 (proj2 (proj2 B))) M)
   as [A J].
 assert (Size:dP e=Pnx P) by exact (proj1 C). fold P in A,J. rewrite <-Size in A,J.
 set (zs:=zoneT (e::ds) (z::t) []).
 specialize (Run l (runsZ (Pnx P) zs Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 fold zs in U. rewrite Size in U.
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
