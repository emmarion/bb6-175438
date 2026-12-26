From L3 Require lin3e304_many lin3e40_w4 lin3ex6_open lin3ex6u_c_x03_v_h36_four lin3h70_third lin3x17_row lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e236_deposit lin3e302_pure lin3e38_lvl lin3e42_fast lin3h32_line.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
From L3 Require Import lin3h42_nine.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation e3 := (e4 (level 5) 0).
Local Notation rich := lin3e288_reserve.rich.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
From L3 Require Import lin3h75_stop.
Local Open Scope Z_scope.
Lemma third_okP ka w c c1 v v0 : (9<=ka<=ka)%nat ->
 c1<=c -> (lin3x34_cap.occThree c) ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seed ka)) ->
 vL (lamT 2) (kapT ka 2) v0=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c1*seed ka)) ->
 lin3e40_w4.lo4K ka<=v0 -> v<=lin3e40_w4.M4K ka ->
 okG (e4 ka w) v.
Proof.
 intros K C01 Dv M M0 Lo Hi. assert (K3:(3<=ka)%nat) by lia.
 pose proof (lin3ex6u_c_x03_v_h36_four.unit_sign ka K) as Sg. pose proof lam4_low as L4.
 assert (B:lin3e40_w4.lo4K ka<=v<=lin3e40_w4.M4K ka).
 { split;[|exact Hi]. revert M M0 Sg. generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s M M0 Sg.
   assert (A0:v0<=v).
   { apply (vL_le (lamT 2) (kapT ka 2) v0 v c1 c (f1*(f2*s)) ltac:(lia) Sg);[rewrite M0;ring|rewrite M;ring|exact C01]. }
   lia. }
 exact (lin3x34_cap.three_ok ka w c v ltac:(lia) Dv M B).
Qed.
Theorem three_rectP ka w c0 x U3 K3 : (9<=ka<=ka)%nat ->
 lin3ex6_open.openReady ka ->
 0<c0 -> (lin3x34_cap.deepUnit c0) -> (K3<=U3)%nat ->
 (forall u, (u<=U3)%nat ->
   vL (lamT 2) (kapT ka 2) (x u)=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(lamT 2^Z.of_nat u*c0*seed ka))) ->
 lin3e40_w4.lo4K ka<=x 0%nat ->
 priceTest (lamT 2) (threshold ka 2) (vL (lamT 2) (kapT ka 2) (x U3)) K3 ->
 rowRect (e4 ka w) (W4 ka c0) x U3 K3.
Proof.
 intros K Lf C0 D0 HK Hx Lo Pt. assert (K3':(3<=ka)%nat) by lia. pose proof lam4_low as L4.
 assert (P4:(4<=PL ka 3)%nat) by (change (PL ka 3) with (Pnx (front3 ka));unfold Pnx;lia).
 assert (Ms:forall c v, massG (e4 ka w) (W4 ka c0) c v ->
   vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*c0*seed ka))).
 { intros c v M. unfold massG,W4 in M. cbn [dlam dkap e4 d4K] in M. rewrite M. apply alg4. }
 split;[exact (lin3e40_w4.lvg4_K ka K3')|]. split;[exact (regA_PL ka 3 K3')|]. split;[exact P4|]. split;[exact L4|].
 split.
 { unfold W4. pose proof (lin3ex6u_c_x03_v_h36_four.unit_sign ka K) as Sg. revert Sg.
   generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
   replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
 split.
 { intros u Hu. unfold massG,W4. cbn [dlam dkap e4 d4K]. rewrite (Hx u Hu). symmetry. apply alg4. }
 split.
 { intros u k v Hk Hu Hkk M. apply Ms in M. cbn [dlam e4 d4K] in M.
   pose proof (Hx 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r in M0.
   pose proof (cf_pos (lamT 2) u k L4) as Cp. pose proof (cf_rect (lamT 2) u k U3 K3 L4 ltac:(lia) Hu Hkk HK) as Ch.
   apply (third_okP ka w (cfL (lamT 2) u k*c0) (1*c0) v (x 0%nat) K);[nia|exact (lin3x34_cap.occ_cf c0 u k D0 Hk)|exact M|exact M0|exact Lo|].
   rewrite (Hx U3 (le_n _)),alg6 in Pt. rewrite alg6 in M.
   assert (Un:0<=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c0*seed ka))).
   { pose proof (lin3ex6u_c_x03_v_h36_four.unit_sign ka K) as Sg. revert Sg.
     generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
     replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
   exact (corner_top (lamT 2) (kapT ka 2) (threshold ka 2) c0 _ v _ _ U3 K3 (lin3e40_w4.M4K ka) ltac:(lia)
     (lin3h70_third.third_threshold ka) Un HK Ch eq_refl Pt M). }
 intros u k b c d Hk Mb Mc Y0.
 apply Ms in Mb. apply Ms in Mc. cbn [dlam e4 d4K] in Mb,Mc.
 exact (lin3x34_cap.three_hit ka c0 u k b c d ltac:(lia) D0 Hk Mb Mc Y0).
Qed.
