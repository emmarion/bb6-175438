From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e565_seed lin3e570_row lin3e573_land lin3e573_order lin3e581_paid lin3e582_route lin3e583_four lin3e584_row lin3e630_seed lin3e637_depth lin3e640_stop lin3e642_clock lin3e642_pay lin3e644_row.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e42_fast lin3e20_zone.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lin3e39_inst.lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e570_row lin3e630_seed lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e573_order lin3e584_row.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque capital lin3e634_seed.next_input rowPrice lin3e566_weight.childWeight.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e302_pure.factor.
From L3 Require Import lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque profile lin3e584_plan.amount lin3e591_orbit.adjustment.
From L3 Require Import lin3e644_row lin3e642_pay lin3e642_clock lin3e637_depth lin3e640_stop lin3e582_route lin3e581_paid lin3e583_four lin3e573_land lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque rowFacts rowFund route lin3e634_seed.next_input visits_left initialBill.
Definition depthTests k :=
 forall z a r A,2<=z -> k=z+a+6 -> rowFacts k z r a A ->
 let d:=profile k z in
 (forall u,u<visits_left a -> rowFund d r u) /\
 (forall u,u+4<=visits_left a -> lin3e581_paid.accepts (dP d) (hitAt d r u)).
Definition rowService d r a :=
 loneAdmission d r /\ initialBill d r /\
 (forall u,u<visits_left a -> rowFund d r u) /\
 (forall u,u+4<=visits_left a -> fourFund d r u).
Lemma pay_one k z a r A :
 2<=z -> k=z+a+6 -> rowFacts k z r a A -> depthTests k ->
 rowService (profile k z) r a.
Proof.
 intros Z0 K H T. destruct (T z a r A Z0 K H) as [F G].
 set (d:=profile k z) in *.
 assert (R:RegA (dP d)) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 assert (B:(0<=capital d r)%Z) by
   exact (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 H))))))).
 pose proof (left_enough a) as J.
 assert (M:forall u,u+4<=visits_left a -> fourFund d r u).
 { intros u L. split;[intros i I0;exact (F i ltac:(lia))|].
   exact (accepted_route (dP d) _ _ (row_hit d r u R B (fun h Y=>F h ltac:(lia))) (G u L)). }
 split;[exact (F 0 ltac:(lia))|]. split;[|exact (conj F M)].
 exact (conj (fun h (Y:1<=h<=4)=>F h ltac:(lia))
    (conj (proj2 (M 1 ltac:(lia))) (proj2 (row_hit d r 1 R B (fun h Y=>F h ltac:(lia)))))).
Qed.
Definition endService k z r b :=
 let f:=profile k in let e:=f (z+b) in let t:=finalPrice f z r b in
 loneAdmission (f z) r /\ fundedRows f z r b 10 /\ initialBill e t /\ lastPrices e t 5.
Lemma pay_deep k b z r A :
 depthTests k -> 2<=z -> k=z+b+6 -> rowFacts k z r b A -> endService k z r b.
Proof.
 intro T. induction b as [|b IH] in z,r,A |- *;intros L K H;
  destruct (pay_one k z _ r A L K H T) as (First & Bill & F & G).
 - unfold endService. rewrite Nat.add_0_r. cbn [finalPrice fundedRows].
   pose proof (left_enough 0).
   exact (conj First (conj I (conj Bill (conj (G 5 ltac:(lia)) (fun i (U:5+4<=i<10)=>F i ltac:(lia)))))).
 - pose proof (left_enough (S b)).
   pose proof (facts_transfer k z r b A 5 ltac:(lia) H (or_intror eq_refl) (G 5 ltac:(lia))
      (G 9 ltac:(pose proof (last_age b);unfold thirdDate in *;pose proof (left_enough b);lia))) as D.
   destruct (IH (S z) _ _ ltac:(lia) ltac:(lia) D) as (Admission & More & End).
   unfold endService. replace (z+S b) with (S z+b) by lia.
   split;[exact First|]. split;[|exact End].
   assert (R:RegA (dP (profile k z))) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
   assert (U:RegA (Pnx (dP (profile k z)))).
   { rewrite <-(proj1 (profile_next k z)). exact (regA_PL k (S (S (rowIndex (S z)))) ltac:(lia)). }
   refine (conj _ (conj R (conj (profile_next k z) (conj U (conj Bill (conj _ (conj Admission More))))))).
   + pose proof (proj1 (proj1 R)). lia.
   + intros i J. apply G. rewrite last_age. rewrite left_clock in J. unfold thirdDate. lia.
Qed.
