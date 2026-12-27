(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e110_to_h08_path e17_to_f74_low e185_to_e650_third e239_to_e506_start e246_to_i25_sizes e267_to_e581_range e290_to_e549_weight
 e305_to_e311_small e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge e491_to_e706_join e522_to_e566_weight e565_to_exv_law e585_to_e684_depth
 e586_to_e762_edge e630_to_e674_lift e645_to_x17_dig.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e644_drive.
Import lin3e570_row lin3e630_seed lin3e20_zone lin3e41_tow lin3e42_fast lin3e573_order lin3e584_row lin3e537_cross lin3e644_row lin3e642_pay
 lin3e642_clock lin3e637_depth lin3e640_stop lin3e582_route lin3e581_paid lin3e583_four lin3e573_land lin3e565_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lamNext lin3e39_inst.kapT lin3e305_room.row_scale lin3e549_second.basePrice lin3e547_product.startMass lin3e39_inst.lam3
 lin3e566_law.thirdBase capital rowPrice lin3e566_weight.childWeight lin3e39_inst.lamT lin3e302_pure.factor profile lin3e584_plan.amount
 lin3e591_orbit.adjustment rowFacts rowFund route visits_left initialBill.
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
End lin3e644_drive.

Module lin3e645_align.
Import lin3e270_range lin3e41_tow lin3e581_range lin3e584_row lin3e570_row lin3e573_land lin3e587_inside lin3e579_age lin3e592_base lin3e644_width
 lin3e644_transfer lin3e642_pay lin3e581_paid lin3e645_wide lin3e645_bill.
Local Opaque lin3e573_order.capital rowPrice.
Theorem aligned_fund k z u r a :
 let d:=profile k z in
 6<=k -> 2<=z<=k -> provision k z r a -> u<visits_left a -> k<lock z u ->
 rowFund d r u.
Proof.
 intros d K Z0 V H T. unfold visits_left in H.
 destruct (all_profiles k z K Z0) as (D & R & C). fold d in D,R,C.
 pose proof (provision_bounds k z _ _ K V D) as B.
 destruct V as (U & W & L).
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 U))))) as A.
 apply (fund_inside d r _ u D R A B ltac:(lia)).
 apply (aligned_inside d r _ u D eq_refl R A B ltac:(lia)).
 apply (proj2 (youngest _ _ _ D C)).
 exact (div_width (S (rowIndex z)) _ (u-u/2) (span k (rowIndex z)) W
   ltac:(pose proof (lock_width _ _ _ _ T (le_n u));unfold childH in *;lia)).
Qed.
Theorem aligned_gate k z r a u :
 let d:=profile k z in
 6<=k -> 2<=z<=k -> provision k z r a -> k<lock z u ->
 (forall v,S u<=v<=u+3 -> rowFund d r v) ->
 lin3e581_paid.accepts (dP d) (hitAt d r u).
Proof.
 intros d K Z0 (U & W & _) T F.
 destruct (all_profiles k z K Z0) as (D & R & C). fold d in D,R,C.
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 U))))) as A.
 pose proof (row_hit d r u R A F) as X.
 set (i:=rowIndex z). exists (childH k i),(childH k i),0.
 destruct (all_width k z K (proj2 Z0)) as [J B].
 exact (wide_hit k i (rowClass z) (span k i) 0 0 0 r u ltac:(lia) ltac:(unfold i,rowIndex;lia)
   J B D (F (S u) ltac:(lia)) (F (S (S u)) ltac:(lia)) (proj1 X) W (lock_width k z u (S u) T ltac:(lia))).
Qed.
End lin3e645_align.

Module lin3e648_wide.
Import lin3e267_class lin3e270_complete lin3e270_range lin3e40_x lin3e41_tow lin3e581_range lin3e584_row lin3e42_fast lin3e570_row lin3e573_land
 lin3e579_age lin3e592_base lin3e579_class lin3e579_tower lin3e644_width lin3e644_transfer lin3e581_paid lin3e645_wide lin3e645_bill.
Local Opaque lin3e573_order.capital rowPrice.
Theorem profiles k z :
 6<=k -> z<=k -> LvD (profile k z) /\ RegA (dP (profile k z)) /\ compatible (profile k z).
Proof.
 intros K Z0. destruct (all_width k z K Z0) as [U V]. unfold childH in U,V.
 split.
 - destruct z as [|z];[rewrite profile_zero;apply fifth_ok;lia|].
   unfold profile. apply valid_descriptor;try lia.
   + exact (clsX_D _ (or_introl eq_refl)).
   + exact (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia)).
 - split;[exact (regA_PL k (S (S (rowIndex z))) ltac:(lia))|].
   unfold profile. apply generated_class;lia.
Qed.
Lemma late_scan k z r a u :
 6<=k -> z<=k -> provision k z r a -> k<lock z u -> alignedScan (profile k z) r u.
Proof.
 intros K Z0 (_ & W & _) T. destruct (profiles k z K Z0) as (D & R & C).
 apply (proj2 (youngest _ _ _ D C)).
 exact (div_width (S (rowIndex z)) _ (u-u/2) (span k (rowIndex z)) W
   ltac:(pose proof (lock_width _ _ _ _ T (le_n u));unfold childH in *;lia)).
Qed.
Theorem late_gate k z r a u :
 let d:=profile k z in
 6<=k -> z<=k -> provision k z r a -> k<lock z u ->
 (forall v,S u<=v<=u+3 -> rowFund d r v) ->
 lin3e581_paid.accepts (dP d) (hitAt d r u).
Proof.
 intros d K Z0 (U & W & _) T F.
 destruct (profiles k z K Z0) as (D & R & C). fold d in D,R,C.
 pose proof (Z.lt_le_incl _ _ (proj1 (proj2 (proj2 (proj2 U))))) as A.
 pose proof (row_hit d r u R A F) as X.
 set (i:=rowIndex z). exists (childH k i),(childH k i),0.
 destruct (all_width k z K Z0) as [J B].
 exact (wide_hit k i (rowClass z) (span k i) 0 0 0 r u ltac:(lia) ltac:(unfold i,rowIndex;lia)
   J B D (F (S u) ltac:(lia)) (F (S (S u)) ltac:(lia)) (proj1 X) W (lock_width k z u (S u) T ltac:(lia))).
Qed.
End lin3e648_wide.
