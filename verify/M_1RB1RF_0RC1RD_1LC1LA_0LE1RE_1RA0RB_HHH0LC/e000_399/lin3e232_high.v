From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e223_place lin3e224_cross lin3e34_tr lin3e228_free lin3e228_two lin3e229_hit lin3e229_facts lin3e229_test lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition smallWindow ka u (st:lst) :=
 match st with (_,_,Some g,Some _) =>
 4*hitValue (upperP ka) (highLast ka u st) (Z.of_N g)<=p4 (qHigh ka)
 | _ =>False end.
Lemma small_value ka b c d :
 (3<=ka)%nat -> boundedU ka b -> boundedU ka c -> boundedU ka d ->
 4*hitValue (upperP ka) d (hitCost (upperP ka) b c)<=p4 (qHigh ka).
Proof.
 intros K (_ & B & _) (_ & C & _) (_ & _ & D).
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 rewrite (hit_closed _ _ _ _ R),p4_eq.
 unfold qHigh,hitY. set (P:=upperP ka) in *.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R) as A.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) D). nia.
Qed.
Lemma tight_price ka r s u st :
 (3<=ka)%nat -> trainOnly st ->
 let st1:=putL ka r st in let st2:=putL ka s st1 in
 let b:=highLast ka r st in let c:=highLast ka s st1 in let d:=highLast ka u st2 in
 boundedU ka b -> boundedU ka c -> boundedU ka d -> smallWindow ka u st2.
Proof.
 destruct st as [[[rs G] [g|]] [a|]]; intros K T;try contradiction.
 intros st1 st2 b c d B C D.
 pose proof (small_value _ _ _ _ K B C D) as M.
 rewrite <- (priced_gap _ _ _ K (proj1 (proj2 B)) (proj1 (proj2 C))) in M. exact M.
Qed.
Lemma high_region P a :
 (5<=P)%nat ->
 4*(a+(4*Z.of_nat (2*S P+2)+8))<=p4 (2*S P+2) ->
 15*5*p4 (S (Pnx P))<=CD P-30*FF (2*P+3)*a.
Proof.
 intros H B. unfold CD,FF. rewrite !p4_eq in *.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ,Nat2Z.inj_add,!Z.pow_succ_r,Z.pow_add_r by lia.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q;lia)).
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 assert (Q:5<=Z.of_nat q) by (unfold q;lia).
 set (x:=4^Z.of_nat q) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) B).
 nia.
Qed.
