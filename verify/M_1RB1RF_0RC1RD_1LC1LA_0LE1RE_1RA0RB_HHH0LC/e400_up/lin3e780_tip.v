From BusyCoq Require Individual62.
From L3 Require lin3e20_zone lin3e213_train lin3e41_tow lin3e42_fast lin3e521_scale lin3e536_block lin3e536_flow lin3e537_contact lin3e537_cross lin3e539_limit lin3e539_unwind lin3e560_touch lin3e93_sweep lin3e9_unit.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e521_scale lin3e42_fast lin3e560_touch lin3e9_unit lin3e539_limit lin3e539_unwind lin3e536_flow lin3e536_block lin3e537_cross lin3e537_contact lin3e213_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K.
Fixpoint tip (w:list lev) : Z :=
 match w with
 | [] => 0%Z
 | [a] => Z.of_N (List.hd 0%N (fst (fst a)))
 | _::t => tip t
 end.
Definition cheapTip e w := (tip w<=16*p4 e)%Z.
Lemma tip_tail w : List.tl w<>[] -> tip w=tip (List.tl w).
Proof. destruct w as [|a [|b t]];intros H;try contradiction;reflexivity. Qed.
Lemma tip_refill ds ss r y :
 tip (refill ds ss r y)=Z.of_nat (y-2).
Proof.
 revert ss r. induction ds as [|d ds IH];intros [|s ss] r.
 1-3: change (Z.of_N (N.of_nat (y-2))=Z.of_nat (y-2));lia.
 rewrite tip_tail.
 - apply IH.
 - cbn [refill List.tl]. destruct ds,ss;discriminate.
Qed.
Lemma tip_bound d p r v :
 let C:=dP d in RegA C -> spacing C p -> loneAdmission d r -> narrowSeed C v ->
 cheapTip (dbHeight C p) (paidContact C p r v).
Proof.
 intros C R S0 F N.
 destruct (proj2 (lone_range d r F)) as [L U].
 pose proof (proj1 (merge_debt C v r R N L)) as G.
 set (Y:=(Z.to_N r+bOf (S C) 0)%N).
 assert (E:(Z.of_N Y-Z.of_N (bOf (S C) 0)=r)%Z) by (unfold Y;lia).
 pose proof (proj1 (lone_contact d r 0%N 0%N Y v [] 0inf R F G (N.le_0_l _) E)) as H.
 pose proof (reward_cap C p r v R L U S0 H) as B.
 pose proof (four_pos (dbHeight C p)).
 unfold cheapTip. change (Z.of_N (N.of_nat (Z.to_nat (reward C p r v)-2))<=16*p4 (dbHeight C p))%Z.
 lia.
Qed.
