From L3 Require lin3e223_place lin3e257_measured lin3e27_geo lin3e38_fin lin3e41_tow lin3e504_hist lin3e555_order lin3e573_order lin3e659_bound lin3e664_prefix lin3e669_align lin3e669_origin lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e27_geo lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K.
From L3 Require Import lin3e38_fin lin3e669_align lin3e555_order lin3e659_bound lin3e664_prefix.
Local Open Scope Z_scope.
Local Opaque wideMarker.
Lemma mark_across d r u j :
 LvD d -> (j<u)%nat ->
 valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (u-1) j.
Proof.
 intros D J.
 assert (E:capital d (valueAt d r u (S j))=
   4*capital d (valueAt d r u j)-3*capital d (valueAt d r (u-1) j)).
 { rewrite !mass_mark by (exact D || lia). unfold gainAt,muL.
   replace (u-j)%nat with (S (u-S j)) by lia.
   replace (u-1-j)%nat with (u-S j)%nat by lia.
   rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia. ring. }
 pose proof (proj1 (proj2 D)) as L. unfold capital,vL in E.
 apply (Z.mul_reg_l _ _ (dlam d-1) ltac:(lia)). nia.
Qed.
Lemma floor_root k u j :
 (7<=k)%nat -> (j<=u)%nat -> 0<=valueAt (lowD k 3) (due k 0%nat) u j.
Proof.
 intros K J. pose proof (floor_value _ _ _ _ (proj1 (bottom_ready k K)) J) as H.
 change (lo2K k<=valueAt (lowD k 3) (due k 0%nat) u j) in H. unfold lo2K in H. lia.
Qed.
Theorem price_ceiling k u :
 let d:=lowD k 3 in let r:=due k 0%nat in let h:=wideMarker d r u in
 (7<=k)%nat -> (0<h)%nat -> valueAt d r u h<=4*AP (upperP k).
Proof.
 intros d r h K H. pose proof (proj1 (bottom_ready k K)) as V.
 destruct (usable d r u V) as (J & _ & B). fold h in J,B.
 pose proof (Nat.Div0.mul_div_le u 2).
 specialize (B (h-1)%nat ltac:(lia)).
 pose proof (floor_root k (u-1) (h-1) K ltac:(lia)) as L. fold d r in L.
 pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
 replace (S (h-1)) with h in E by lia.
 change (dlo d<=valueAt d r u (h-1)<=AP (upperP k)) in B. lia.
Qed.
