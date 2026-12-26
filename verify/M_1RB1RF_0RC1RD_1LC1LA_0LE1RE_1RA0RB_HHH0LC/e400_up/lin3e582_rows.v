From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e257_budget lin3e232_odd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3e9_inv lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate lin3e258_forecast lin3e277_balance lin3e277_rows lin3e276_stop lin3e582_child lin3e299_loose lin3e537_drive.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem route_stop d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 (5<=P)%nat -> readyRow d r rs G g gf -> short_input P x g gf ->
 stops_above P r row x g gf.
Proof.
 intros row P x J B A s n Y S0 R.
 destruct (route_child d r rs G g gf s n Y B S0 R)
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
Lemma route_last d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in
 readyRow d r rs G g gf ->
 last_test d r (brief row) -> run_rows d [] row [] r.
Proof.
 intros row B [J A]. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 destruct (route_stop d r rs G g gf J B A s n Y S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (Run l Rt) as (dst & U & V).
 exists dst. split;[exact U|].
 exists Bs,u,m. exact (conj E (conj T (conj M (conj eq_refl V)))).
Qed.
Lemma route_lift d e ds r rs G g gf z t :
 let row:lst:=(rs,G,Some g,Some gf) in let v:=brief row in
 dP e=Pnx (dP d) -> readyRow d r rs G g gf -> run_rows e ds z t (forecast d r v) ->
 run_rows d (e::ds) row (z::t) r.
Proof.
 intros row v Size B N. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 set (P:=dP d) in *.
 destruct (route_child d r rs G g gf s n Y B S0 R)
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
Theorem route_drive d ds ss r rs G g gf C x v :
 let P:=dP d in let row:lst:=(rs,G,Some g,Some gf) in
 readyRow d r rs G g gf ->
 drives (Pnx P) ds ss (forecast d r (brief row)) C x v ->
 drives P (d::ds) (row::ss) r C x v.
Proof.
 intros P row B N s n Y S0 R l Rt.
 destruct (route_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 B))) M)
   as [A J].
 specialize (Run l (runsZ (Pnx P) (zoneT ds ss [loose C v]) Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
