From L3 Require lin3e20_zone lin3e223_place lin3e318_three lin3e41_tow lin3e437_six lin3e554_source lin3e573_order lin3e659_bound lin3e664_prefix lin3e669_align lin3e717_cap lin3e725_tag lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e41_tow lin3e223_place lin3e573_order.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K.
From L3 Require Import lin3e669_align lin3e659_bound lin3e664_prefix.
Local Open Scope Z_scope.
Local Opaque wideMarker.
From L3 Require Import lin3e717_cap lin3e318_three lin3e437_six lin3e554_source lin3e725_tag.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX initialUpper.
Lemma second_ready k : (7<=k)%nat -> viable (secondD k) (initialUpper k) /\ rapid (secondD k).
Proof. intro K. split;[exact (proj1 (plain_second k K))|apply middle_rapid;lia]. Qed.
Lemma second_digit k u j : (7<=k)%nat -> (j<u)%nat ->
 valueAt (secondD k) (initialUpper k) u j mod 4=3.
Proof. intros K J. exact (plain_digit _ _ _ _ (plain_second k K) J). Qed.
Lemma floor_second k u j :
 (7<=k)%nat -> (j<=u)%nat -> 0<=valueAt (secondD k) (initialUpper k) u j.
Proof.
 intros K J. pose proof (floor_value _ _ _ _ (proj1 (second_ready k K)) J) as H.
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 (second_ready k K))))))) H).
Qed.
Theorem second_ceiling k u :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in
 (7<=k)%nat -> (0<h)%nat -> valueAt d r u h<=4*AP ((Pnx (upperP k))).
Proof.
 intros d r h K H. pose proof (proj1 (second_ready k K)) as V.
 destruct (usable d r u V) as (J & _ & B). fold h in J,B.
 pose proof (Nat.Div0.mul_div_le u 2).
 specialize (B (h-1)%nat ltac:(lia)).
 pose proof (floor_second k (u-1) (h-1) K ltac:(lia)) as L. fold d r in L.
 pose proof (mark_across d r u (h-1) (proj1 V) ltac:(lia)) as E.
 replace (S (h-1)) with h in E by lia.
 change (dlo d<=valueAt d r u (h-1)<=AP ((Pnx (upperP k)))) in B. lia.
Qed.
