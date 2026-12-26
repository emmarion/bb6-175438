From L3 Require lin3e223_place lin3e237_amount lin3e238_capacity lin3e238_formula lin3e238_range lin3e238_small lin3e27_geo lin3e38_fin lin3e38_k2 lin3e39_inst lin3e39_link lin3e40_l3 lin3e504_age lin3e504_band lin3e504_hist lin3e511_scale lin3e515_fund lin3e516_law lin3e516_origin lin3e516_range lin3e522_origin.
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
From L3 Require Import lin3e515_fund lin3e40_l3 lin3e39_link lin3e237_amount lin3e238_formula lin3e238_range lin3e238_small lin3e39_inst.
Local Open Scope Z_scope.
Local Opaque kap2K aged due upperP.
From L3 Require Import lin3e516_origin.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 budget3.
From L3 Require Import lin3e516_law lin3e516_range.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque remainder.
From L3 Require Import lin3e238_capacity.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
Local Opaque budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
From L3 Require Import lin3e522_origin lin3e504_hist.
Local Open Scope Z_scope.
Lemma delayed_tiny ka d i : (i<=d)%nat -> (60<=ka)%nat -> (spanT (S (S d))<=ka)%nat ->
 tiny3 ka (aged ka (4*i+(d-1)) (due ka d)).
Proof.
 unfold spanT. intros I K H.
 set (j:=(4*i+(d-1))%nat). set (u:=anchor ka d).
 pose proof (aged_band ka d j ltac:(lia) ltac:(unfold j;lia)) as (L & _ & V).
 unfold lo2K in L. fold j.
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
Lemma up_mass ka d j : vL lam3 (kap3K ka) (highAge ka d j)=
 muL lam3^Z.of_nat j*vL lam3 (kap3K ka) (remainder ka d).
Proof.
 induction j as [|j IH].
 - change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   change (highAge ka d (S j)) with (reG lam3 (kap3K ka) (highAge ka d j)).
   rewrite vL_reG,IH. ring.
Qed.
Lemma up_bound ka d j : (60<=ka)%nat -> (1<=d)%nat ->
 (spanT (S (S d))<=ka)%nat ->
 vL lam3 (kap3K ka) (budget3 ka (aged ka (4*j+(d-1)) (due ka d)))=
 (muL lam2^4)^Z.of_nat j*vL lam3 (kap3K ka) (remainder ka d).
Proof.
 intros K D H. rewrite (full_amount ka d K D H),!triple_factor by lia.
 unfold anchor. rewrite !aged_mass,Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r,Z.pow_mul_r by lia.
 change (Z.of_nat 4) with 4. ring.
Qed.
Theorem age_range ka d j : (j<=d)%nat -> (60<=ka)%nat -> (1<=d)%nat ->
 (spanT (S (S d))<=ka)%nat ->
 lo3K ka<=highAge ka d j<=M3K ka /\ 0<=vL lam3 (kap3K ka) (highAge ka d j).
Proof.
 intros I K D H.
 destruct (remaining_range ka d K D H) as [[L _] V].
 destruct (third_range ka _ ltac:(lia) (delayed_tiny ka d j I K H)) as [[_ U] _].
 assert (A:1<=muL lam3^Z.of_nat j<= (muL lam2^4)^Z.of_nat j).
 { split;[pose proof (Z.pow_pos_nonneg (muL lam3) (Z.of_nat j) ltac:(reflexivity) ltac:(lia));lia|].
   apply Z.pow_le_mono_l;split;apply Z.lt_le_incl;reflexivity. }
 assert (B:vL lam3 (kap3K ka) (remainder ka d)<=vL lam3 (kap3K ka) (highAge ka d j)<=
  vL lam3 (kap3K ka) (budget3 ka (aged ka (4*j+(d-1)) (due ka d)))).
 { rewrite up_mass,up_bound by lia. split.
   - rewrite <- Z.mul_1_l at 1. apply Z.mul_le_mono_nonneg_r;lia.
   - apply Z.mul_le_mono_nonneg_r;lia. }
 split;[|lia]. pose proof lam3_ge as H0. unfold vL in B. clear - L U B H0. nia.
Qed.
