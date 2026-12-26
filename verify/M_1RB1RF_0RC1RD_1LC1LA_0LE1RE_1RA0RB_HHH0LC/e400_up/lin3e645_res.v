From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e267_class lin3e35_kap lin3e41_tow lin3e267_law lin3e570_row lin3e573_order lin3e579_speed lin3e9_inv lin3e27_geo lin3e39_inst lin3e555_order lin3e579_sync lin3e644_width.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma div_residue k i cl h a b w r v j :
 let d:=descriptor k i cl h a b w in
 3<=k -> 2*S j<=PbK k -> LvD d ->
 deep_div (S i) (capital d r) ->
 S j<=speed (S i)*(v-v/2)+2*speed (S i) ->
 (rowPrice d r v mod mZ j=residue k j i)%Z.
Proof.
 intros d K J D V A. unfold residue. apply (cancel_value d _ _ _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k j (S i) K J).
 - change ((capital d (valueAt d r v (v/2))) mod mZ j=0)%Z.
   rewrite mass_mark by (exact D || (pose proof (Nat.Div0.mul_div_le v 2);lia)).
   unfold gainAt. rewrite <-Z.mul_assoc.
   pose proof (div_width (S i) _ (v-v/2) j V A) as B.
   change ((dlam d^Z.of_nat (v-v/2)*capital d r) mod mZ j=0)%Z in B.
   rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos j);lia). reflexivity.
Qed.
