From L3 Require lin3e223_place lin3e227_upper lin3e259_index lin3e27_geo lin3e309_factors lin3e318_three lin3e38_fin lin3e38_k2 lin3e41_inv lin3e41_tow lin3e504_hist lin3e546_gate lin3e547_product lin3e548_cut lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e696_last lin3e696_law lin3e697_bound lin3e697_mass.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e41_tow lin3e223_place lin3e227_upper lin3e259_index lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product lin3e548_cut lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e696_last.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque increase startMass limitMass base_power root_power rootLimit lin3e83_law.pK lin3e35_kap.P0K.
From L3 Require Import lin3e697_bound lin3e318_three lin3e696_law.
Local Open Scope Z_scope.
Local Transparent increase startMass limitMass.
Local Opaque valueAt.
Lemma paid_mass d r C m :
 LvD d -> rapid d -> (m<=C)%nat ->
 capital d (tollL (dP d))<=gainAt (dlam d) C m*capital d r ->
 tollL (dP d)<=valueAt d r C m /\
 ~(gainAt (dlam d) C m*capital d r<=capital d (dM d)).
Proof.
 intros D (G & _ & _ & L & A & _) J. rewrite <-mass_mark by assumption.
 unfold capital,vL. intro T.
 assert (B:tollL (dP d)<=valueAt d r C m) by nia. split;[exact B|nia].
Qed.
From L3 Require Import lin3e41_inv.
Local Open Scope Z_scope.
Lemma specialize_mass k h c a b t e n j x y z r C :
 let d:=d2T k h c a b t e n j x y z in
 LvD d -> rapid d ->
 vL lam2 a (tollL (upperP k))<=increase C*vL lam2 a r ->
 tollL (dP d)<=valueAt d r C (markerAt 2 C) /\ ~(increase C*vL lam2 a r<=vL lam2 a t).
Proof.
 intros d D R.
 assert (J:(markerAt 2 C<=C)%nat) by (unfold markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 exact (paid_mass d r C _ D R J).
Qed.
From L3 Require Import lin3e697_mass.
Local Opaque startMass limitMass.
Lemma full_after k C :
 (7<=k)%nat -> 2^41*root_power k<=increase C*startMass k ->
 rootFull k C /\ ~ rootLimit k C.
Proof.
 intros K E. destruct (bottom_ready k K) as [V R].
 pose proof (specialize_mass k (k+5) (c2K k) (kap2K k) (lo2K k) (M2K k) false
   (k+5) (D02K k) (k+5) (k+6) 3 (due k 0%nat) C (proj1 V) R) as Q.
 rewrite initial_eq in E.
 specialize (Q (Z.le_trans _ _ _ (full_cost k K) E)). destruct Q as [T U].
 split;[exact T|]. intro P. apply U.
 apply (proj1 (full_limit k C)) in P. rewrite initial_eq,final_eq in P. exact P.
Qed.
Local Opaque rootDate.
Lemma root_squeeze k C :
 (7<=k)%nat -> 0<=increase C -> 0<=increase (S C) ->
 increase C*2^(207+2*Z.of_nat k)<=2^31*base_power k ->
 2^41*base_power k<=increase (S C)*2^(199+2*Z.of_nat k) ->
 rootDate k=S C /\ rootCase k (rootDate k).
Proof.
 intros K A B X Y. destruct (full_after k _ K (root_lower k _ K B Y)) as [T U].
 pose proof (at_cut k _ C ltac:(lia) (root_date k K)) as L.
 pose proof (at_cut k _ (S C) ltac:(lia) (root_date k K)) as H.
 pose proof (proj1 L (root_upper k _ K A X)) as P.
 assert (J:~(S C<rootDate k)%nat) by (intro W;exact (U (proj2 H W))).
 assert (D:rootDate k=S C) by lia.
 split;[exact D|]. rewrite D. right. left. exact T.
Qed.
