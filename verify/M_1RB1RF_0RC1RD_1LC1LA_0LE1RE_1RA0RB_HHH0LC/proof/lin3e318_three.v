From L3 Require Import e184_to_e227_upper e232_to_e493_land e305_to_e311_small e30_to_e40_chk e313_to_e593_input e38_to_e579_speed e39_to_w08_pow.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e41_tow lin3e9_unit lin3e27_geo.
Import lin3e41_tow lin3e41_fin lin3e38_lvl lin3e9_unit lin3e27_geo lin3e39_inst lin3e257_gate lin3e227_upper lin3e305_room lin3e318_ratio.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rapid d :=
 16<=dlam d /\ 0<=dkap d /\ 0<=dM d /\ dM d<=AP (dP d) /\
 AP (dP d)<tollL (dP d) /\ tollL (dP d)<=50*dM d.
Lemma middle_rapid ka a b c : (3<=ka)%nat -> rapid (d3K ka a b c).
Proof.
 intro H. split;[change (16<=lamT 1);vm_compute;discriminate|].
 exact (conj (kap_all ka 1 H) (toll_ratio _ (regPL ka 2 H))).
Qed.
Lemma triple_gain l k M T X Y :
 16<=l -> 0<=k -> 0<=M -> T<=50*M -> 0<=Y ->
 Y*vL l k M<=X -> l^3*(Y*vL l k T)<=muL l^3*X.
Proof.
 intros L K A B C F.
 assert (I:0<=vL l k M) by (unfold vL;nia).
 assert (J:vL l k T<=50*vL l k M).
 { unfold vL. pose proof (Z.mul_le_mono_nonneg_l T (50*M) (l-1) ltac:(lia) B). nia. }
 assert (U:0<=Y*vL l k M) by (apply Z.mul_nonneg_nonneg;assumption).
 eapply Z.le_trans with (l^3*(Y*(50*vL l k M))).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;assumption.
 - replace (l^3*(Y*(50*vL l k M))) with ((50*l^3)*(Y*vL l k M)) by ring.
   eapply Z.le_trans with (muL l^3*(Y*vL l k M)).
   + apply Z.mul_le_mono_nonneg_r;[exact U|exact (cube_ratio l L)].
   + apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|exact F].
Qed.
Theorem three_markers d r i :
 rapid d -> ~roomR d r i -> tollL (dP d)<=outR d r (i+3).
Proof.
 intros (L & K & M & _ & _ & B) N.
 apply over_bound;[lia|].
 rewrite Nat2Z.inj_add,!Z.pow_add_r by lia. change (Z.of_nat 3) with 3.
 rewrite (Z.mul_comm (_^Z.of_nat i) (_^3)),(Z.mul_comm (muL _^Z.of_nat i) (_^3)),<-!Z.mul_assoc.
 apply (triple_gain _ _ (dM d) _ _ _ L K M B);[apply Z.pow_nonneg;lia|].
 exact (Z.lt_le_incl _ _ (proj1 (Z.nle_gt _ _) N)).
Qed.
