From L3 Require lin3e263_age lin3e283_age lin3e287_level lin3e302_limit lin3e303_bound lin3e303_number lin3e38_lvl lin3e39_inst lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_lvl lin3e263_age lin3e39_inst lin3e283_age lin3e287_level.
Import ListNotations.
From L3 Require Import lin3e302_limit lin3e303_bound lin3e303_number.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition numeric_row ka i d :=
 dP d=PL ka (S i) /\ dlam d=lamT i /\ dkap d=kapT ka i /\
 dM d=((4^Z.of_nat (dP d)-(12*Z.of_nat (dP d)+16))/4)%Z.
Lemma numeric_table ka v x u y a j w i :
 numeric_row ka i (table_at ka v x u y a j w i).
Proof. destruct i as [|[|[|[|i]]]];repeat split;reflexivity. Qed.
Local Opaque dlam dP dkap dM lin3e27_geo.vL pull lamT kapT PL.
Lemma numeric_limit ka A b i n d :
 numeric_row ka i d ->
 limit d (row_mode A b i) (row_date b i n) (4^S n)=
 capacity ka i (marks A b i n+2*4^n) (4^S n).
Proof.
 intros (P & L & K & M). unfold limit,capacity.
 rewrite (proj2 (markers_exact A b i n)),M,P,L,K. reflexivity.
Qed.
Local Opaque limit capacity marks.
Theorem numeric_bound n ka A b i (D:nat->ldat) :
 (forall j,numeric_row ka (i+j) (D j)) ->
 tower_bound n D (Stamp (row_mode A b i) n 1) (row_date b i n)=ceiling ka A b i n.
Proof.
 revert i D. induction n as [|n IH];intros i D G.
 - specialize (G 0). rewrite Nat.add_0_r in G. exact (numeric_limit _ _ _ _ _ _ G).
 - pose proof (G 0) as R. rewrite Nat.add_0_r in R.
   cbn [tower_bound ceiling source]. rewrite (numeric_limit _ _ _ _ _ _ R),age_lower,
     next_row_date,(proj1 (markers_exact A b i (S n))),(proj1 R),(proj1 (proj2 R)).
   change (over (Stamp (row_mode A b i) (S n) 1)) with (Stamp (older (row_mode A b i)) n 1).
   rewrite next_mode. rewrite IH;[reflexivity|].
   intro j. replace (S i+j) with (i+S j) by lia. exact (G (S j)).
Qed.
