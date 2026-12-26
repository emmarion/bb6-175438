From L3 Require lin3e227_upper lin3e257_measured lin3e27_geo lin3e318_three lin3e41_tow lin3e504_hist lin3e548_count lin3e555_order lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e664_prefix lin3e669_origin lin3e696_room lin3e697_bridge lin3e697_mass lin3e699_bound lin3e699_pin lin3e702_case lin3e715_compare lin3e83_law lin3e9_unit.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e41_tow lin3e83_law lin3e227_upper lin3e257_measured lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e547_product.increase lin3e547_product.startMass lin3e547_product.limitMass lin3e309_factors.base_power lin3e309_factors.root_power lin3e546_gate.rootLimit pK lin3e35_kap.P0K.
From L3 Require Import lin3e318_three lin3e9_unit lin3e697_mass lin3e697_bridge lin3e702_case lin3e659_bound lin3e664_head.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque valueAt.
Local Open Scope Z_scope.
Local Transparent lin3e309_factors.root_power.
From L3 Require Import lin3e664_prefix.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque valueAt wideMarker.
From L3 Require Import lin3e715_compare lin3e663_drift lin3e548_count lin3e699_bound lin3e699_pin lin3e696_room.
Local Open Scope nat_scope.
Lemma selects d r q :
 viable d r -> rapid d -> 36<=q ->
 (gainAt (dlam d) q 17*capital d r<=capital d (AP (dP d)))%Z ->
 (capital d (tollL (dP d))<=gainAt (dlam d) q 18*capital d r)%Z ->
 wideMarker d r q=18 /\ pays d r q.
Proof.
 intros V A Q B C. destruct V as (D & _ & X & _).
 rewrite <-mass_mark in B by (exact D||lia).
 pose proof (proj1 (paid_mass d r q 18 D A ltac:(lia) C)) as T.
 destruct A as (L & _ & _ & _ & W & _).
 assert (M:(valueAt d r q 17<=AP (dP d))%Z) by (unfold capital,vL in B;nia).
 assert (J:18<=q/2) by (apply Nat.div_le_lower_bound;lia).
 destruct (reached_bar d r q 18 J (Z.lt_le_trans _ _ _ W T)) as [F U].
 assert (E:wideMarker d r q=18).
 { destruct (lt_dec (wideMarker d r q) 18) as [Y|Y];[|lia].
   pose proof (mark_order d r q (wideMarker d r q) q 17 D X ltac:(lia)
     ltac:(lia) ltac:(lia) ltac:(lia)). unfold forced in F. lia. }
 split;[exact E|]. unfold pays. now rewrite E.
Qed.
Local Transparent pK.
Theorem preceding_count k q :
 let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> lowerBand k q -> wideMarker d r q=18 /\ pays d r q.
Proof.
 intros d r K H.
 assert (L:36<=q).
 { pose proof (fourth_date k q K (lower_multiplier _ _ H)).
   pose proof (proj1 (turn_spec k K)). pose proof (psize k ltac:(lia)).
   assert (36<=lastRoom k) by (unfold lastRoom;apply Nat.div_le_lower_bound;unfold pK in *;lia).
   lia. }
 destruct (bottom_ready k K) as [V A].
 destruct (marker_bracket k q K H ltac:(lia)) as [B C].
 rewrite initial_eq in B,C. exact (selects d r q V A L B C).
Qed.
