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
From L3 Require Import lin3e213_pair lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e222_values lin3e492_band lin3e492_up lin3e497_prove.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem second_ascent ka w rho m g l Xs r :
 (6<=ka)%nat -> (4100<=w)%nat -> paidM ka 26 7 rho m ->
 Z.of_nat w=cycleGap ka 20 5 -> ccUK ka<=Z.of_nat g ->
 0<signedM ka 26 7 w /\
 exists s n, childNumbers ka 26 7 w s n /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^g *> r) rho m -[tm]->+
 ascent ka l Xs s n g r.
Proof.
 intros K W M A G. assert (H:(3<=ka)%nat) by lia.
 destruct (cycle_bounds ka 20 5 w K ltac:(lia) ltac:(unfold expOK;lia) ltac:(lia) A) as [L U].
 destruct (build_wide ka 26 7 w rho m 9 H W M L U (next_child_window ka w K A L))
   as (ct & s & inc & C & Y).
 split;[rewrite (child_short _ _ _ _ H);change (0<=childTest ka 26 7 w) in L;lia|].
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W M C Y).
 - exact (climb_child ka rho m w g l Xs r ct s inc C G).
Qed.
