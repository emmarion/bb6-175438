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
From L3 Require Import lin3e82_word lin3e116_abs lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition priceV p := 2*p4 (S p)-2.
Definition branchK I := if Nat.eqb (bres I) 1 then K1 else KE.
Definition branchH I := if Nat.eqb (bres I) 1 then [] else [0%nat].
Definition firstV q p I :=
 let H:=priceV (S p) in
 match bres I with
 | O => 4*I+4-H
 | 1%nat => (-I+3+p4 (S q))/2-H
 | 2%nat => I-14-H
 | _ => I-17-H
 end.
Definition pairV q p I :=
 let J:=firstV q p I in
 (if Nat.eqb (bres I) 0 then J-14 else 4*J+4)-priceV p.
Definition enoughV q p I :=
 4*(mqZ (Z.of_nat q)+1)+64*Z.of_nat q+100<=p4 p /\
 8*p4 (S (S p))<=I /\ I+8*p4 (S (S p))<=p4 (S q).
Definition oneV q p I : sst :=
 match bres I with
 | O => (KV,[0%nat],S q,firstV q p I)
 | 1%nat => (K1,[],q,firstV q p I)
 | _ => (KE,[0%nat],q,firstV q p I)
 end.
Definition twoV q p I : sst := (branchK I,branchH I,S q,pairV q p I).
Lemma first_marker q p I : enoughV q p I ->
 vmk (KV,[0%nat],q,I) (6*lin3e0_fastphi.LpF (S p))%N=Some (oneV q p I).
Proof.
 intros (Budget & Low & High).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold vmk,oneV,firstV,priceV. cbv zeta. unfold lval. cbn [hv]. rewrite sixLz,<-p4_eq.
 rewrite !fourS in *.
 destruct (bres I) as [|[|[|b]]];cbv zeta;
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity.
Qed.
