From L3 Require lin3e227_upper lin3e257_measured lin3e318_three lin3e41_tow lin3e504_hist lin3e555_order lin3e573_order lin3e653_find lin3e659_bound lin3e664_head lin3e669_origin lin3e697_bridge lin3e697_mass lin3e702_case lin3e710_rear lin3e712_mass lin3e9_unit.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e257_measured lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e547_product.increase lin3e547_product.startMass lin3e547_product.limitMass lin3e309_factors.base_power lin3e309_factors.root_power lin3e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
From L3 Require Import lin3e318_three lin3e9_unit lin3e697_mass lin3e697_bridge lin3e712_mass lin3e702_case lin3e659_bound lin3e664_head lin3e653_find lin3e710_rear.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque valueAt.
Lemma zero_paid d r u :
 LvD d -> rapid d ->
 (capital d (tollL (dP d))<=dlam d^Z.of_nat u*capital d r)%Z ->
 wideMarker d r u=0 /\ pays d r u.
Proof.
 intros D A H.
 pose proof (paid_mass d r u 0 D A ltac:(lia)) as L.
 unfold gainAt in L. rewrite Nat.sub_0_r,Z.mul_1_l in L.
 pose proof (proj1 (L H)) as Pay.
 assert (B:wideMarker d r u=0).
 { destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
    as (_ & _ & G). fold (wideMarker d r u) in G.
   destruct (Nat.eq_dec (wideMarker d r u) 0);[assumption|].
   specialize (G 0 ltac:(lia)). apply Z.leb_le in G. unfold rapid in A. lia. }
 split;[exact B|]. unfold pays. rewrite B. exact Pay.
Qed.
Theorem lower_zero k q :
 7<=k -> lowerBand k q -> headCount k q=0 /\
 pays (lowD k 3) (lin3e504_hist.due k 0) (S q).
Proof.
 intros K F. destruct (bottom_ready k K) as [V A].
 apply (zero_paid _ _ _ (proj1 V) A). pose proof (lower_payment k q K F) as L.
 rewrite initial_eq in L. exact L.
Qed.
