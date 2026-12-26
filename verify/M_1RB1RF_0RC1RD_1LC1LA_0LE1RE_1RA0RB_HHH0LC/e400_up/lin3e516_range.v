From L3 Require lin3e223_place lin3e238_capacity lin3e238_formula lin3e238_range lin3e238_small lin3e27_geo lin3e38_fin lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e504_age lin3e504_band lin3e504_hist lin3e511_scale lin3e515_fund lin3e516_law lin3e516_origin.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e504_hist lin3e504_band lin3e223_place lin3e38_fin lin3e38_k2.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
Local Open Scope nat_scope.
Local Opaque kap2K c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e504_age lin3e511_scale.
Local Open Scope nat_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e511_scale.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K due lin3e512_range.payout lin3e507_seq.fee.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K upperP aged lin3e507_seq.fee lin3e257_div.token lin3e512_range.payout lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap due.
From L3 Require Import lin3e515_fund lin3e40_l3 lin3e238_formula lin3e238_range lin3e238_small lin3e39_inst.
Local Open Scope Z_scope.
Local Opaque kap2K aged due upperP.
From L3 Require Import lin3e516_origin.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e237_amount.budget3.
From L3 Require Import lin3e516_law lin3e238_capacity.
Local Open Scope Z_scope.
Lemma anchor_tiny ka d : (60<=ka)%nat -> (spanT (S (S d))<=ka)%nat ->
 tiny3 ka (anchor ka d).
Proof.
 unfold spanT. intros K H.
 set (j:=(d-1)%nat). set (u:=anchor ka d).
 pose proof (aged_band ka d j ltac:(lia) ltac:(unfold j;lia)) as (L & _ & V).
 unfold lo2K in L. unfold u,anchor. fold j.
 pose proof (kap_positive ka ltac:(lia)) as C.
 pose proof (band_max _ _ (aged_band ka d (11+j) ltac:(lia) ltac:(unfold j;lia))) as B.
 split;[lia|]. split;[exact C|].
 apply (room_tiny lam2 _ (aged ka j (due ka d)) _ (M2K ka) eq_refl ltac:(lia) C).
 - unfold M2K. change ((4^Z.of_nat (upperP ka)-(12*Z.of_nat (upperP ka)+16))/4<=4^Z.of_nat (upperP ka)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia)). lia.
 - assert (Y:vL lam2 (kap2K ka) (aged ka (11+j) (due ka d))<=vL lam2 (kap2K ka) (M2K ka))
      by (unfold vL,lam2;lia).
   eapply Z.le_trans;[|exact Y]. rewrite !aged_mass,Nat2Z.inj_add,Z.pow_add_r by lia.
   rewrite <-Z.mul_assoc. rewrite <-aged_mass.
   apply Z.mul_le_mono_nonneg_r;[exact V|apply Z.lt_le_incl;reflexivity].
Qed.
Theorem remaining_range ka d :
 (60<=ka)%nat -> (1<=d)%nat -> (spanT (S (S d))<=ka)%nat ->
 lo3K ka<=remainder ka d<=M3K ka /\ 0<=vL lam3 (kap3K ka) (remainder ka d).
Proof.
 intros K D H. rewrite (full_amount ka d K D H).
 exact (third_range ka _ ltac:(lia) (anchor_tiny ka d K H)).
Qed.
