From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e213_pair lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e222_values lin3e492_band lin3e492_up lin3e492_quick.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem tested_ascent ka i j d w rho m g l Xs r :
 (6<=ka)%nat -> (2<=j)%nat -> expOK i j -> (i+6<=12*ka)%nat ->
 (2*S (ka+d)<=P0K ka)%nat -> next_test_at ka i j d=true ->
 (4100<=w)%nat -> paidM ka (i+6) (S (S j)) rho m ->
 Z.of_nat w=cycleGap ka i j -> ccUK ka<=Z.of_nat g ->
 0<signedM ka (i+6) (S (S j)) w /\
 exists s n, childNumbers ka (i+6) (S (S j)) w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K J E I R T W M A G. assert (H:(3<=ka)%nat) by lia.
 destruct (cycle_bounds ka i j w K J E I A) as [L U].
 rewrite <-(next_window ka i j w d K R J E A L) in T.
 destruct (build_wide ka (i+6) (S (S j)) w rho m d H W M L U T)
   as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ H);change (0<=childTest ka (i+6) (S (S j)) w) in L;lia|].
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
