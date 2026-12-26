From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e257_gate lin3e257_budget lin3e232_odd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3e9_inv lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e276_stop lin3e425_enter lin3e277_rows lin3e393_column.
Local Open Scope Z_scope.
Theorem ad_carry d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 (5<=P)%nat -> LvD d -> InvLd d row -> Firstd d r rs ->
 allowed d r (brief row) -> short_input P x g gf ->
 stops_above P r row x g gf.
Proof.
 intros row P x J D H F B A s n Y S0 R.
 destruct (ad_enter d r rs G g gf s n Y D H F B (proj1 A) S0 R)
   as (Bs & u & m & E & T & U & Run).
 destruct (proj2 B) as (C & V & _).
 destruct (measured_short P x g gf u m J A C V U) as (M & L).
 destruct (stop_odd (Pnx P) u m _ (proj1 U) L) as (O & Next).
 exists Bs,u,m. refine (conj E (conj T (conj U _))).
 intros l Rt. eexists. split.
 - exact (progress_evstep_trans _ _ _ _ (Run l Rt)
     (Next (ls l (btoks Bs)) (den Rt 0inf))).
 - exact (conj O (conj M eq_refl)).
Qed.
Local Open Scope nat_scope.
Lemma ad_stop d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in
 LvD d -> InvLd d row -> Firstd d r rs -> allowed d r (brief row) ->
 last_test d r (brief row) -> run_rows d [] row [] r.
Proof.
 intros row D H F B [J A]. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 destruct (ad_carry d r rs G g gf J D H F B A s n Y S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (Run l Rt) as (dst & U & V).
 exists dst. split;[exact U|].
 exists Bs,u,m. exact (conj E (conj T (conj M (conj eq_refl V)))).
Qed.
Lemma ad_end d r v :
 last_test d r v -> allowed d r v -> end_run d r v.
Proof.
 intros S0 B rs G g f s <- D H F.
 exact (ad_stop d r rs G g f D H F B S0).
Qed.
