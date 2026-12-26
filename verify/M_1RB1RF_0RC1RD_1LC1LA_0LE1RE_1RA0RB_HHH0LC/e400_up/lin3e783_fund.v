From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e584_row lin3e637_depth lin3e642_clock lin3e642_pay lin3e644_drive lin3e646_variable lin3e781_fields lin3e783_restore lin3e783_service lin3e783_test.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e584_row lin3e42_fast lin3e642_pay.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e637_depth lin3e642_clock lin3e644_drive lin3e781_fields lin3e783_service lin3e783_restore lin3e565_seed lin3e783_test lin3e646_variable.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount lin3e39_inst.lamT lin3e39_inst.kapT lin3e634_seed.next_input Pnx lin3e93_sweep.p4 lin3e579_speed.speed lin3e585_origin.digits visits_left.
Theorem service_all k z r a A :
 1<=z -> k=z+a+6 -> rowTerms k z r a A -> endService k z r a.
Proof.
 intros L K H. destruct (input_service _ _ _ _ _ L K H) as (First & Bill & F & G).
 destruct a as [|b].
 - unfold endService. rewrite Nat.add_0_r. cbn [finalPrice fundedRows].
   pose proof (left_enough 0).
   exact (conj First (conj I (conj Bill (conj (G 5 ltac:(lia)) (fun i (U:5+4<=i<10)=>F i ltac:(lia)))))).
 - pose proof (left_enough (S b)).
   pose proof (return_facts k z r b A ltac:(lia) H (G 5 ltac:(lia))
      (G 9 ltac:(pose proof (last_age b);unfold thirdDate in *;pose proof (left_enough b);lia))) as D.
   destruct (pay_deep k b (S z) _ _ (lin3e646_variable.row_tests k) ltac:(lia) ltac:(lia) D) as (Admission & More & End).
   unfold endService. replace (z+S b) with (S z+b) by lia.
   split;[exact First|]. split;[|exact End].
   assert (R:RegA (dP (profile k z))) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
   assert (U:RegA (Pnx (dP (profile k z)))).
   { rewrite <-(proj1 (profile_next k z)). exact (regA_PL k (S (S (rowIndex (S z)))) ltac:(lia)). }
   refine (conj _ (conj R (conj (profile_next k z) (conj U (conj Bill (conj _ (conj Admission More))))))).
   + pose proof (proj1 (proj1 R)). lia.
   + intros i J. apply G. rewrite last_age. rewrite left_clock in J. unfold thirdDate. lia.
Qed.
Theorem prior_service k z a :
 z+a+7=k -> endService k (S z) (prior k z) a.
Proof.
 intro E. exact (service_all k (S z) _ a _ ltac:(lia) ltac:(lia) (first_terms k z a ltac:(lia) E)).
Qed.
