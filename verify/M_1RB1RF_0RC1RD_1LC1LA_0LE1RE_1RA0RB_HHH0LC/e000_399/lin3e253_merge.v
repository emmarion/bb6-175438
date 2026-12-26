From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e27_merge lin3e30_carry lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_upper lin3e251_deposit lin3e40_lvg lin3e40_w4 lin3e38_lvl.
Import ListNotations.
From L3 Require Import lin3e253_space lin3e252_class.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition advance4 ka d (st:lst) : lst :=
 let '(rs,G,a,b):=st in let P:=front4 ka in
 let l:=newLv (KR P) d rs in let x:=last l 0 in
 match a with
 | None => (l,six4 ka,Some (Z.to_N (gz G+4*x-KR P-tollL P)),b)
 | Some g =>
   let A:=128*4^Z.of_nat P in let q:=(2*S P+2)%nat in
   (removelast l,Z.to_N ((A+1)*x+OGc (S P) (KR P) true),None,
      Some (Z.to_N (Z.of_N g-4-(A*x+PEc (S P) (KR P) true-psi (FE q tE) 0)-Z.of_nat (cOv q))))
 end.
Lemma merge4 ka h r X :
 (3<=ka)%nat -> pre4 ka (waiting4 ka h) -> allows4 ka r ->
 AscV (front4 ka) (Z.of_N X) r (zone4 ka (waiting4 ka h)) X
    (zone4 ka (advance4 ka r (waiting4 ka h))) /\
 pre4 ka (advance4 ka r (waiting4 ka h)).
Proof.
 intros K U (F & C).
 pose proof (lvg4_K ka K) as V.
 change (PL ka 3) with (front4 ka) in V.
 destruct (lvG_merge _ _ _ _ _ _ _ _ _ _ _ V (Z.of_N X) r [] (N.of_nat h) []
   U F C) as (A & B & _).
 rewrite N2Z.id in A. exact (conj A B).
Qed.
