From L3 Require lin3e565_tail lin3e573_order lin3e584_plan lin3e584_row lin3e641_seed lin3e644_transfer lin3e647_price lin3e648_initial lin3e653_find lin3e653_site lin3e653_start lin3e697_pair lin3e698_second lin3e698_third.
From Coq Require Import Arith Lia ZArith NArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e549_second.basePrice lin3e305_room.row_scale lin3e309_factors.base_power lin3e309_factors.root_power lin3e547_product.startMass lin3e83_law.pK lin3e39_inst.lam3 lin3e302_pure.factor.
From L3 Require Import lin3e653_start lin3e697_pair.
Local Open Scope Z_scope.
Local Opaque lin3e570_row.rowPrice horizonX lin3e549_normal.accepts lin3e554_source.initialUpper.
From L3 Require Import lin3e573_order lin3e584_row lin3e584_plan lin3e565_tail lin3e641_seed lin3e644_transfer lin3e647_price lin3e648_initial lin3e653_site lin3e653_find lin3e698_second lin3e698_third.
Local Open Scope nat_scope.
Local Opaque fourthAge profile amount horizonY capital.
Theorem fourth_end k a :
 k=a+7 -> thirdLength (horizonY k)<=S (bound_age (S a)) ->
 fourthAge k=thirdLength (horizonY k).
Proof.
 intros E B. pose proof (proj1 (proj1 (initial_rules k a 5 E))) as D.
 pose proof (proj1 (fourth_facts k a E)) as F.
 pose proof (proj2 (provision_bounds k 0 _ _ ltac:(lia) F D)) as H.
 destruct F as [(_ & _ & _ & V & _) _].
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength (horizonY k))) as P.
 change (priceStop (profile k 0) (amount k 0) (thirdLength (horizonY k)) (fourthAge k)) in P.
 destruct P as (L & [A|A] & _);[exact A|].
 destruct (Nat.eq_dec (fourthAge k) (thirdLength (horizonY k))) as [J|J];[exact J|].
 pose proof (row_order _ _ (fourthAge k) (bound_age (S a)) D (Z.lt_le_incl _ _ V) ltac:(lia)) as M.
 exact (False_rect _ (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ A (Z.le_trans _ _ _ M H)))).
Qed.
Theorem lower_seven : horizonY 7=207 /\ fourthAge 7=49.
Proof.
 assert (E:horizonY 7=207).
 { refine (third_end 7 206 (le_n _) _ _).
   - rewrite (proj1 second_seven). vm_compute. reflexivity.
   - rewrite scale_seven. vm_compute. discriminate. }
 split;[exact E|]. pose proof (fourth_end 7 0 eq_refl) as H.
 rewrite E in H.
 exact (H (le_n 49)).
Qed.
