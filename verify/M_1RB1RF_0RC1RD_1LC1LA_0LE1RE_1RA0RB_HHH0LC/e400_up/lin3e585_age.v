From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e555_order lin3e573_order lin3e570_row lin3e579_age lin3e579_speed lin3e579_tower lin3e267_class lin3e579_sync lin3e270_range lin3e267_law lin3e35_kap lin3e581_range lin3e572_depth lin3e579_capital lin3e584_row lin3e584_plan lin3e516_order lin3e585_unit lin3e585_origin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition startDigits k z :=
 odd_at (digits (rowIndex z)) (15*capital (profile k z) (amount k z)).
Lemma at_entry k y D q z :
 exactCash (rowIndex z) (planned k y D q z) -> startDigits k z.
Proof.
 unfold exactCash,cash. cbv beta iota zeta delta [desc base planned]. exact (fun H=>H).
Qed.
Theorem scan_date k z u :
 60<=k -> z<=k -> startDigits k z ->
 let i:=rowIndex z in
 (alignedScan (profile k z) (amount k z) u <->
    k+2*i+15<=speed (S i)*(u-u/2+3)).
Proof.
 intros K H V i.
 destruct (profile_width k z K H) as (B & _).
 assert (J:2*S (span k i)<=PbK k) by (unfold childH in B;unfold i;lia).
 rewrite (youngest _ _ _ (proj1 (profile_ok k z K H))
   (generated_class k i (rowClass z) (span k i) 0 0 0 ltac:(lia) J)).
 unfold enoughAge. change (((lamT (S i)^Z.of_nat (u-u/2)*capital (profile k z) (amount k z))
    mod mZ (span k i)=0)%Z <-> k+2*i+15<=speed (S i)*(u-u/2+3)).
 rewrite (scaled_width _ _ _ _ _ V). fold i. unfold span,digits.
 rewrite (Nat.mul_add_distr_l (speed (S i)) (u-u/2) 3). assert (8<=speed (S i)) by
   (unfold speed;pose proof (Nat.pow_nonzero 2 (S i) ltac:(lia));lia).
 lia.
Qed.
Lemma paid_residue k i cl h a b w r v j :
 let d:=descriptor k i cl h a b w in
 3<=k -> 2*S j<=PbK k -> LvD d ->
 odd_at (digits i) (15*capital d r) ->
 S j<=speed (S i)*(v-v/2)+digits i ->
 (rowPrice d r v mod mZ j=residue k j i)%Z.
Proof.
 intros d K J D V A. unfold residue. apply (cancel_value d _ _ _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k j (S i) K J).
 - change ((capital d (valueAt d r v (v/2))) mod mZ j=0)%Z.
   rewrite mass_mark by (exact D || (pose proof (Nat.Div0.mul_div_le v 2);lia)).
   unfold gainAt. rewrite <-Z.mul_assoc.
   pose proof (proj2 (scaled_width j _ (S i) _ (v-v/2) V) A) as B.
   change ((dlam d^Z.of_nat (v-v/2)*capital d r) mod mZ j=0)%Z in B.
   rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos j);lia). reflexivity.
Qed.
