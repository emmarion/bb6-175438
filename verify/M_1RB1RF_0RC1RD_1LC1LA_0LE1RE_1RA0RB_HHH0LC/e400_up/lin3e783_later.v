From L3 Require lin3e267_class lin3e267_law lin3e271_full lin3e272_residue lin3e27_geo lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_tow lin3e555_order lin3e570_block lin3e570_row lin3e570_slots lin3e573_land lin3e573_order lin3e579_speed lin3e579_sync lin3e580_sound lin3e581_gate lin3e581_range lin3e783_width lin3e9_inv.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e267_class lin3e35_kap lin3e38_lvl lin3e41_tow lin3e581_range lin3e267_law lin3e271_full lin3e272_residue lin3e570_block lin3e570_row lin3e570_slots lin3e573_land lin3e579_speed lin3e580_sound lin3e581_gate lin3e9_inv lin3e27_geo lin3e39_inst lin3e555_order lin3e579_sync.
Import ListNotations.
From L3 Require Import lin3e573_order lin3e783_width.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lamT kapT lin3e20_zone.Pnx lin3e93_sweep.p4 speed lin3e585_origin.digits.
Lemma later_residue k i cl h a b w r v j :
 let d:=descriptor k i cl h a b w in
 3<=k -> 2*S j<=PbK k -> LvD d ->
 priorDiv (S i) (capital d r) ->
 S j<=speed (S i)*(v-v/2)+(2*speed (S i)-7) ->
 (rowPrice d r v mod mZ j=residue k j i)%Z.
Proof.
 intros d K J D V A. unfold residue. apply (cancel_value d _ _ _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k j (S i) K J).
 - change ((capital d (valueAt d r v (v/2))) mod mZ j=0)%Z.
   rewrite mass_mark by (exact D || (pose proof (Nat.Div0.mul_div_le v 2);lia)).
   unfold gainAt. rewrite <-Z.mul_assoc.
   pose proof (prior_width (S i) _ (v-v/2) j V A) as B.
   change ((dlam d^Z.of_nat (v-v/2)*capital d r) mod mZ j=0)%Z in B.
   rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos j);lia). reflexivity.
Qed.
Theorem later_hit k i cl h a b w r u :
 let d:=descriptor k i cl h a b w in let j:=childH k i in
 6<=k -> 2<=i -> 2*S j<=PbK k -> j<=PL k 2 -> LvD d ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 (0<=hitAt d r u)%Z ->
 priorDiv (S i) (capital d r) -> S j<=speed (S i)*(S u-S u/2)+(2*speed (S i)-7) ->
 allGate (2*S (dP d)+2) j j 0 (Z.to_N (hitAt d r u) mod 4^N.of_nat (S j))=true.
Proof.
 intros d j K I0 H J D F G X V0 A.
 assert (L:forall v,S u<=v -> (rowPrice d r v mod mZ j=residue k j i)%Z).
 { intros v V. apply (later_residue k i cl h a b w r v j ltac:(lia) H D V0).
     eapply Nat.le_trans;[exact A|]. apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
     pose proof (Nat.div_mod (S u) 2 ltac:(lia)).
     pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le v 2). lia. }
 assert (E:(hitAt d r u mod mZ j=bill k i mod mZ j)%Z).
 { unfold hitAt,feeAt.
   rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (L _ (le_n _)) (L (S (S u)) ltac:(lia))). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite <-Y. exact (bill_gate k i K I0).
Qed.
