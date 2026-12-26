From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e238_cross lin3e38_sz lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e245_last lin3e38_lvl lin3e244_move lin3e244_loop lin3e245_test lin3e229_hit lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition narrow3 ka u (st:lst) :=
 match st with (_,_,Some g,Some _) =>
 4*hitValue (front3 ka) (frontLast ka u st) (Z.of_N g)<=p4 (even4 ka)
 | _ =>False end.
Lemma small3 ka b c d :
 (3<=ka)%nat -> bounded3 ka b -> bounded3 ka c -> bounded3 ka d ->
 4*hitValue (front3 ka) d (hitCost (front3 ka) b c)<=p4 (even4 ka).
Proof.
 intros K (_ & B & _) (_ & C & _) (_ & _ & D).
 pose proof (proj1 (regA_PL ka 2 K)) as R. change (PL ka 2) with (front3 ka) in R.
 rewrite (hit_closed _ _ _ _ R),p4_eq.
 unfold even4,hitY. set (P:=front3 ka) in *.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R) as A.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) D). nia.
Qed.
Lemma tight3 ka r s u st :
 (3<=ka)%nat -> waiting st ->
 let st1:=advance3 ka r st in let st2:=advance3 ka s st1 in
 let b:=frontLast ka r st in let c:=frontLast ka s st1 in let d:=frontLast ka u st2 in
 bounded3 ka b -> bounded3 ka c -> bounded3 ka d -> narrow3 ka u st2.
Proof.
 destruct st as [[[rs G] [g|]] [a|]]; intros K T;try contradiction.
 intros st1 st2 b c d B C D.
 pose proof (small3 _ _ _ _ K B C D) as M.
 rewrite <- (priced3 _ _ _ K (proj1 (proj2 B)) (proj1 (proj2 C))) in M. exact M.
Qed.
