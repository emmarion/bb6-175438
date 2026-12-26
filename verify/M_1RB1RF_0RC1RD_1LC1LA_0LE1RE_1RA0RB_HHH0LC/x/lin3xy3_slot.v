(* lin3xy3_slot (stage lin3xy3; written by work/lin3xy3/gen.py from lin3ya8_z_xt1_lguard): THE SLOT AFTER THE LINE'S C = 1 ROOT for a price up to 6 X (there 4 X), with lin3xv5_poly's steps. *)
From L3 Require lin3e227_relay lin3xv5_poly lin3x93_wide lin3x05_wide.
From L3 Require lin3e257_gate lin3e257_measured lin3e259_index lin3e38_fin lin3e38_lvl lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e669_align lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e722_price lin3e725_tag lin3e735_plain lin3e9_unit lin3xs6_z_f10_guard lin3f27_link lin3h15_e504_hist lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate lin3h70_root lin3h78_wide lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3h99_nine lin3h99_price lin3i42_link lin3i43_root lin3i43_rslot lin3xs6_z_v13_link lin3v13_scan lin3w09_rect lin3x03_mid lin3x05_wide lin3x07_lend lin3x08_ready.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h15_e505_step lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Local Notation C := (4*m+13).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<C -> RLt ka Q.
Hypothesis Low : (x0<=6*4^Z.of_nat P0)%Z.
Lemma k7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka k7))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 k7 x).
Qed.
Lemma low_four : (x0<=6*4^Z.of_nat P0)%Z. Proof. exact Low. Qed.
Lemma low_ap : (x0<=APz (dP d0))%Z.
Proof.
 pose proof Low as L.
 rewrite (lin3h95_root.root_size ka 3) in *. pose proof (proj1 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as S9.
 pose proof (lin3h78_wide.ap_form P0 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as A. change (lin3e38_lvl.PL ka 1) with P0 in S9.
 change (Pnx (PK ka)) with P0. rewrite A. pose proof (lin3w09_rect.four_big P0 ltac:(clear - S9;lia)) as F.
 revert L F S9. generalize x0 (4^Z.of_nat P0)%Z P0. clear. intros. lia.
Qed.
Lemma mark_c : markerAt 2 C=2*m+7.
Proof. unfold lin3e259_index.markerAt. replace (C+1) with ((2*m+7)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma mark_s : markerAt 2 (S C)=2*m+7.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (S C+1) 2 (2*m+7) 1) by (clear;lia). clear. lia. Qed.
Lemma early_at (v j:nat) : 2<=v -> v<C -> j=markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due true ka v) j).
Proof. intros L U ->. exact (lin3h99_price.early_gen ka v k7 L (Lim v U)). Qed.
Lemma wide_contact : lin3xv5_poly.widePriceV P0 (lin3e257_gate.outR d0 (@due true ka C) (2*m+7)).
Proof.
 assert (E:lin3e257_gate.outR d0 (@due true ka C) (2*m+7)=x0).
 { rewrite mark_c,(lin3h70_root.bottom_priceL true ka C (2*m+7) ltac:(clear - K;lia)). symmetry. exact (@lin3h15_e505_pay.mark_out true ka C (2*m+7) ltac:(clear - K;lia)). }
 rewrite E. destruct (lin3h70_root.bottom_readyL true ka k7) as (Vi & _).
 split;[|split;[exact low_four|]].
 - rewrite mark_c. pose proof (lin3e669_align.floor_value _ _ C (2*m+7) Vi ltac:(clear;lia)) as H.
   change (lin3e38_fin.lo2K ka<=valueAt d0 r0 C (2*m+7))%Z in H. unfold lin3e38_fin.lo2K in H. revert H. generalize (valueAt d0 r0 C (2*m+7)). clear. intros. lia.
 - apply lin3e725_tag.plain_digit;[exact pl0|rewrite mark_c;clear;lia].
Qed.
Lemma root_form : lin3x03_mid.cutRow n m 2=@advance true ka C (@advance true ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))).
Proof. replace C with (S (2*((2*m+4)+2))) by (clear;lia). reflexivity. Qed.
Theorem line_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 2) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m 2)=(F1,3).
Proof.
 rewrite root_form,(lin3h99_nine.two_adv ka (2*((2*m+4)+2)) C ((2*m+4)+2)). replace (S (2*m+4+2)) with (2*m+7) by (clear;lia).
 split;[|reflexivity].
 pose proof (lin3i43_rslot.reg_rootG ka k7) as Rg. pose proof (lin3i43_rslot.four_rootG ka) as F4.
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & _).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) Rg F4
   (early_at (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (early_at (2*(2*m+4+2)) (2*m+4+2) ltac:(clear;lia) ltac:(clear;lia) T4) as A0.
 pose proof (lin3xv5_poly.wide_savedV P0 _ _ _ Rg F4 A0 wide_contact (lin3x93_wide.rich_richW _ _ Zr)) as S0. cbv zeta in S0. rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact F4|]. split;[exact (lin3xv5_poly.wide_middleV P0 _ Rg F4 wide_contact)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 Rg))|exact (proj2 S0)].
Qed.
End Line.
