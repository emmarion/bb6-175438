From L3 Require lin3e270_range lin3e570_row lin3e573_land lin3e579_age lin3e581_range lin3e582_route lin3e584_row lin3e587_edge lin3e587_inside lin3e592_base lin3e592_limit lin3e630_seed lin3e641_band lin3e642_pay lin3e644_drive lin3e645_close lin3e645_wide lin3e646_variable lin3e647_price lin3e686_pay lin3e781_fields lin3e783_coeff lin3e783_input lin3e783_later lin3e783_test lin3e783_width.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_row lin3e570_row lin3e573_land lin3e581_range lin3e587_inside lin3e644_drive lin3e645_wide lin3e592_limit lin3e592_base lin3e641_band lin3e642_pay lin3e783_width lin3e783_test lin3e783_later lin3e783_coeff lin3e781_fields lin3e686_pay lin3e579_age lin3e582_route lin3e630_seed lin3e647_price lin3e270_range lin3e783_input lin3e646_variable lin3e645_close.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT profile lin3e584_plan.amount prior lin3e573_order.capital rowFund lin3e41_tow.dP.
Theorem first_terms k z a :
 7<=k -> z+a+7=k -> rowTerms k (S z) (prior k z) a (earlyCoef z).
Proof.
 intros K E. destruct (early_credit k z a K E) as (B & L & T).
 split;[exact (conj B (conj T L))|].
 split;[apply early_coefficient|]. intros h M H.
 exact (early_offset k z a h M E H).
Qed.
Theorem input_rules k z r a A h :
 1<=z -> k=z+a+6 -> rowTerms k z r a A ->
 rowRules (profile k z) r h.
Proof.
 intros L E T. set (d:=profile k z) in *.
 destruct (positive_row k z ltac:(lia) ltac:(lia)) as (D & R & C). fold d in D,R,C.
 destruct (proj1 T) as (Credit & V & Floor).
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 Credit))))) as B.
 assert (Late:forall u,k<lock z u -> alignedScan d r u).
 { intros u J. apply (proj2 (youngest _ _ _ D C)).
   exact (prior_width (S (rowIndex z)) _ (u-u/2) (span k (rowIndex z)) V
     ltac:(pose proof (prior_lock k z u u J (le_n u));unfold childH in *;lia)). }
 split;[exact D|]. split;[exact B|]. split.
 - intros u High.
   assert (W:lin3e587_edge.inRange d r u) by exact (conj Floor High).
   apply (fund_inside d r u u D R B W (le_n _)).
   destruct (le_dec (lock z u) k) as [J|J].
   2:{ exact (aligned_inside d r u u D eq_refl R B W (le_n _) (Late u ltac:(lia))). }
   destruct (with_coeff _ _ (proj1 (proj2 T))) as (f & OK & Eq). subst A.
   pose proof (base_room z u). assert (K:60<=k) by lia.
   pose proof (fun j (I:j<=u/2)=>test_marker f OK k r a z u j K ltac:(lia) T I
      (mark_in_range d r u u j D B W (le_n _) I)
      (lin3e646_variable.early_marker f OK k z u j ltac:(unfold rowIndex;lia) I J)) as All.
   split;[intros j I;exact (proj1 (All j I))|exact (proj2 (All _ (le_n _)) eq_refl)].
 - split.
   2:{ intros u _ j I Y. destruct (le_dec (lock z u) k) as [J|J].
       - destruct (with_coeff _ _ (proj1 (proj2 T))) as (f & OK & Eq). subst A.
         pose proof (base_room z u).
         exact (proj1 (test_marker f OK k r a z u j ltac:(lia) ltac:(lia) T I Y
           (lin3e646_variable.early_marker f OK k z u j ltac:(unfold rowIndex;lia) I J))).
       - destruct D as (_ & _ & _ & _ & Land & _).
         exact (Land _ (Late u ltac:(lia) j I) Y). }
   intros j F. split;[exact F|]. set (u:=h+4*j) in *.
   assert (W:forall v,S u<=v<=u+3 -> rowFund d r v) by (intros v Y;apply F;lia).
   pose proof (row_hit d r u R B W) as P. apply (accepted_route _ _ _ P).
   destruct (le_dec (lock z u) k) as [J|J].
   + destruct (with_coeff _ _ (proj1 (proj2 T))) as (f & OK & Eq). subst A.
     pose proof (base_room z u).
     exact (test_child f OK k r a z u ltac:(lia) ltac:(lia) T W
       (lin3e646_variable.early_child f OK k z u J)).
   + set (i:=rowIndex z). exists (childH k i),(childH k i),0.
     destruct (all_width k z ltac:(lia) ltac:(lia)) as [Y U].
     exact (later_hit k i (rowClass z) (span k i) 0 0 0 r u ltac:(lia) ltac:(unfold i,rowIndex;lia)
       Y U D (W (S u) ltac:(lia)) (W (S (S u)) ltac:(lia)) (proj1 P) V
       (prior_lock k z u (S u) ltac:(lia) ltac:(lia))).
Qed.
Theorem input_service k z r a A :
 1<=z -> k=z+a+6 -> rowTerms k z r a A ->
 rowService (profile k z) r a.
Proof.
 intros L E T. set (d:=profile k z).
 destruct (input_rules k z r a A 0 L E T) as (D & B & Pay & _).
 pose proof (proj1 (proj2 (positive_row k z ltac:(lia) ltac:(lia)))) as R.
 assert (F:forall u,u<visits_left a -> rowFund d r u).
 { intros u H. apply Pay. unfold visits_left in H.
   exact (credit_high k _ _ _ _ u ltac:(lia) (proj1 (proj1 T)) D eq_refl ltac:(lia)). }
 assert (G:forall u,u+4<=visits_left a -> fourFund d r u).
 { intros u H. destruct (input_rules k z r a A u L E T) as (_ & _ & _ & P & _).
   specialize (P 0). rewrite Nat.mul_0_r,Nat.add_0_r in P. apply P. intros i I0. apply F. lia. }
 pose proof (left_enough a).
 split;[exact (F 0 ltac:(lia))|]. split;[|exact (conj F G)].
 exact (conj (fun h (Y:1<=h<=4)=>F h ltac:(lia))
   (conj (proj2 (G 1 ltac:(lia))) (proj2 (row_hit d r 1 R B (fun h Y=>F h ltac:(lia)))))).
Qed.
