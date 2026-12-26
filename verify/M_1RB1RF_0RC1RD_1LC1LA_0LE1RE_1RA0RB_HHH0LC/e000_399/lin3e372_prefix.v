From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e228_loop.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e255_tick lin3e221_loop lin3e255_run lin3e255_depth lin3e369_depth lin3e137_cnt.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition PrefixBoth d :=
 forall q, 0<q -> q<=turns d ->
 forall n irr k i t l Rt a b e tail ss ss' c j,
 let ka:=level n in let ds:=root ka a b e::tail in
 TowD ds -> 2<=j -> window ka i t (q-1+j) -> 2*(k+4*q)<=cntA (S n) irr ->
 path q ds ka i t ss=Some ss' ->
 TowerBoth n irr k i t l Rt ds ss c ->
 phase ss'=phase ss+q /\
 exists dst, c -[tm]->+ dst /\
 TowerBoth n irr (k+4*q) (i+8*q) (t+2*q) l Rt ds ss' dst.
Theorem depth_prefix d : 3<=d -> PrefixBoth d.
Proof.
 intro D. induction D as [|d D IH].
 - intros q Q U. change (q<=1) in U. replace q with (turns 3) by (change (1=q);lia).
   exact both_three.
 - intros q Q U. rewrite double_turns in U by exact D.
   destruct (le_dec q (turns d)) as [Small|Large];[exact (IH q Q Small)|].
   set (p:=turns d) in *. set (r:=q-p).
   assert (E:q=p+r) by (unfold r;lia).
   rewrite E. cbv zeta. intros n irr k i t l Rt a b e tail ss ss' c j T A W J X H.
   apply path_split in X. destruct X as (mid & X1 & X2).
   assert (P:0<p) by (unfold p,turns;pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia).
   assert (W1:window (level n) i t (p-1+j)) by (eapply window_shrink;[exact W|lia|lia]).
   assert (W2:window (level n) (i+8*p) (t+2*p) (r-1+j)).
   { apply window_tail;[replace (p+(r-1+j)) with (p+r-1+j) by lia;exact W|lia]. }
   destruct (depth_both d D n irr k i t l Rt a b e tail ss mid c j T A W1
     ltac:(fold p;lia) X1 H) as (C1 & c1 & P1 & H1).
   destruct (IH r ltac:(lia) ltac:(lia) n irr (k+4*p) (i+8*p) (t+2*p)
     l Rt a b e tail mid ss' c1 j T A W2 ltac:(lia) X2 H1) as (C2 & dst & P2 & H2).
   fold p in C1. split;[lia|]. exists dst. split;[exact (progress_trans _ _ _ _ P1 P2)|].
   replace (k+4*(p+r)) with (k+4*p+4*r) by lia.
   replace (i+8*(p+r)) with (i+8*p+8*r) by lia.
   replace (t+2*(p+r)) with (t+2*p+2*r) by lia. exact H2.
Qed.
