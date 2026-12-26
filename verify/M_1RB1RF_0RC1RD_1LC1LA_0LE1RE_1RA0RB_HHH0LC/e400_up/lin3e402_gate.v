From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition oneEnd y t := -8*t+8+16*p4 y.
Definition evenEnd y t := -8*t-16+32*p4 y.
Lemma one_gate y t g :
 let n:=Z.of_nat y in let h:=Z.of_N g in
 1<=n -> 4*(mdvZ n+1)+32*n+80<=h ->
 bres t=2%nat -> 2*h<=t -> t+2*h<=2*p4 y ->
 vendV (K1,[],y,t) g = Some (K1,[0%nat],S y,oneEnd y t-h) /\
 12*Z.of_nat (S y)<=oneEnd y t-h.
Proof.
 intros n h N0 Size Mod Low Top.
 assert (M:0<=mdvZ n) by (unfold mdvZ;nia).
 unfold oneEnd,vendV,lval. cbv zeta. cbn [hv]. rewrite Mod.
 change (Z.of_nat 2) with 2. fold n h.
 repeat match goal with |- context[(?x <=? ?z)%Z] =>
   rewrite (proj2 (Z.leb_le x z) ltac:(lia)) end.
 split;[reflexivity|unfold n in *;lia].
Qed.
Lemma even_gate y t g :
 let n:=Z.of_nat y in let h:=Z.of_N g in
 1<=n -> 4*(mdeZ n+1)+32*n+80<=h ->
 bres t=2%nat -> 2*h<=t -> t+2*h<=4*p4 y ->
 vendV (KE,[0%nat],y,t) g = Some (KE,[],S (S y),evenEnd y t-h) /\
 12*Z.of_nat (S (S y))<=evenEnd y t-h.
Proof.
 intros n h N0 Size Mod Low Top.
 assert (M:0<=mdeZ n) by (unfold mdeZ;nia).
 unfold evenEnd,vendV,lval. cbv zeta. cbn [hv]. rewrite Mod.
 change (Z.of_nat 2) with 2. change (Z.of_nat 0) with 0. fold n h.
 repeat match goal with |- context[(?x <=? ?z)%Z] =>
   rewrite (proj2 (Z.leb_le x z) ltac:(lia)) end.
 split;[reflexivity|unfold n in *;lia].
Qed.
