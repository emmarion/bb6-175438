From BusyCoq Require TM.
From L3 Require lin3e0_fastphi.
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
From L3 Require Import lin3e82_word lin3e116_abs lin3e213_train lin3e93_sweep lin3e401_first.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_bounds q p I : enoughV q p I ->
 let J:=firstV q p I in
 4*p4 (S p)<=J /\
 match bres I with 1%nat => Nat.even (bres J)=true | _ => bres J=2%nat end.
Proof.
 intros (Budget & Low & High) J.
 destruct (bres_spec I) as (x & E & R).
 destruct (bres_spec J) as (y & F & S0a).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold J,firstV,priceV in *. rewrite !fourS in *.
 destruct (bres I) as [|[|[|[|b]]]];try lia.
 all: match goal with |- context [bres ?z] => destruct (bres z) as [|[|[|[|c]]]] end;
  cbn [Nat.even] in *;split;try reflexivity;lia.
Qed.
Lemma next_marker q p I : enoughV q p I ->
 vmk (oneV q p I) (6*lin3e0_fastphi.LpF p)%N=Some (twoV q p I).
Proof.
 intro E. pose proof (first_bounds _ _ _ E) as (A & R).
 destruct E as (B & _).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold oneV,twoV,branchK,branchH,pairV,priceV. cbv zeta.
 destruct (bres I) as [|[|[|b]]];cbn [Nat.eqb].
 all: unfold vmk;cbv zeta;rewrite sixLz,<-p4_eq;unfold lval;cbn [hv].
 all: try rewrite R.
 all: rewrite fourS in A;rewrite !fourS.
 all: try (repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity).
 destruct (bres_spec (firstV q p I)) as (_ & _ & T).
 destruct (bres (firstV q p I)) as [|[|[|[|c]]]];try discriminate;try lia;
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity.
Qed.
