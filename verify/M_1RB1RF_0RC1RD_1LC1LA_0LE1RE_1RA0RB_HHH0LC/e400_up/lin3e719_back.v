From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e659_bound lin3e663_drift lin3e664_prefix lin3e669_origin lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e27_geo lin3e555_order lin3e259_index lin3e664_head lin3e695_law lin3e702_case lin3e715_mark.
Local Open Scope nat_scope.
Lemma step_ratio l v j :
 (2<=l)%Z -> j+18<=v -> (l^19<=muL l^18)%Z ->
 (gainAt l (S v) j<=gainAt l v (j+18))%Z.
Proof.
 intros L J. unfold gainAt. replace (S v-j) with (19+(v-(j+18))) by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. rewrite <-Z.mul_assoc. intro H.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact H].
Qed.
Lemma step_back v j :
 j+18<=v -> (gainAt lam2 (S v) j<=gainAt lam2 v (j+18))%Z.
Proof.
 intro J. apply step_ratio;[unfold lam2;lia|exact J|vm_compute;discriminate].
Qed.
Lemma rewind_price d r v j :
 viable d r -> dlam d=lam2 -> j+18<=v ->
 (valueAt d r (S v) j<=valueAt d r v (j+18))%Z.
Proof.
 intros [D [_ [B _]]] L J.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B (step_back v j J)) as W.
 rewrite <-L in W. rewrite <-!mass_mark in W by (exact D || lia).
 pose proof (proj1 (proj2 D)). unfold capital,vL in W. nia.
Qed.
Definition wideRoom k q :=
 let C:=rootDate k in C<=q /\ 18*(q-C+1)+2<=markerAt 2 C.
Lemma paid_earlier d r C q :
 viable d r -> dlam d=lam2 -> C<=q -> 18*(q-C+1)<=C ->
 (tollL (dP d)<=valueAt d r q 18)%Z ->
 (tollL (dP d)<=valueAt d r C (18*(q-C+1)))%Z.
Proof.
 intros V L H B X. set (t:=q-C).
   assert (Run:forall a,a<=t ->
     (tollL (dP d)<=valueAt d r (q-a) (18*(a+1)))%Z).
   { induction a as [|a I];intro A.
     - rewrite Nat.sub_0_r. exact X.
     - specialize (I ltac:(lia)).
       replace (q-a) with (S (q-S a)) in I by (unfold t in *;lia).
       replace (18*(S a+1)) with (18*(a+1)+18) by lia.
       exact (Z.le_trans _ _ _ I (rewind_price d r (q-S a) (18*(a+1)) V L
         ltac:(unfold t in *;lia))). }
   specialize (Run t (le_n _)). replace (q-t) with C in Run by (unfold t;lia). exact Run.
Qed.
Theorem first_wide k q :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> lowerBand k q -> wideRoom k q ->
 rootFirst k C /\ wideMarker d r C+2<=markerAt 2 C.
Proof.
 intros C d r K H [U J]. fold C in U,J.
 destruct (preceding_count k q K H) as [E P]. unfold pays in P. rewrite E in P.
 set (h:=18*(q-C+1)).
 assert (B:h<=C/2).
 { unfold markerAt in J. pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). pose proof (Nat.Div0.mul_div_le (C+1) 2).
   unfold h. lia. }
 destruct (bottom_ready k K) as [V A]. pose proof (Nat.Div0.mul_div_le C 2).
 pose proof (paid_earlier d r C q V eq_refl U ltac:(fold h;lia) P) as X. fold h in X.
 split.
 - left. exact (Z.le_trans _ _ _ X (mark_order d r C h C (C/2) (proj1 V)
     (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) B)).
 - pose proof (proj2 (reached_bar d r C h B
     (Z.lt_le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 A))))) X))).
   fold h in J. lia.
Qed.
