From L3 Require lin3e273_merge.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h17_limit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_gate lin3h20_admt lin3h22_values lin3h22_general lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e252_formula lin3e302_pure lin3e42_fast lin3h32_line lin3e522_land lin3e534_size.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e580_sound lin3h40_row lin3h32_rows lin3h42_rect lin3h42_nine.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3e39_inst.
Local Open Scope Z_scope.
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation rowRoute := lin3h40_row.rowRoute.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation extent := lin3e534_size.extent.
From L3 Require Import lin3i31_cert.
Theorem two_route ka j : (9<=ka<=26)%nat -> (j<=38)%nat -> certW ka j ->
 rowRoute (e2 ka) (W2 ka) (fun u=>am ka u) 0.
Proof.
 intros K J Cert.
 assert (S2:(ka+7<=@lin3h16_e511_scale.spanT true 2)%nat) by (change (@lin3h16_e511_scale.spanT true 2) with 34%nat;lia).
 pose proof (lin3h17_limit.origin_small ka (4*0+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (K7:(7<=ka<=31)%nat) by lia.
 assert (PL:forall Q, (Q<=811)%nat -> @rootLimit true ka Q) by (intros Q HQ;exact (lin3h17_limit.origin_small ka Q ltac:(lia) HQ)).
 assert (Good:forall u k v, (k<=u)%nat -> (u+k<=0)%nat -> massG (d3K ka 17 17 0) (W2 ka) (cfL lam3 u k) v -> @goodValue true ka 0 v).
 { intros u k v H1 H2 M. apply (proj1 (lin3h32_rows.mass_bridge ka _ v)) in M. rewrite <-(cf_coef u k H1) in M.
   exists (coefAt u k). split;[exact M|]. split;[|exact (coef_div u k)].
   split;[exact (coef_low u k)|]. pose proof (coef_high u k H1). pose proof (wt_mono (u+k) 0 H2). lia. }
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact (regA_PL ka 2 ltac:(lia))|].
 split;[change (dP (d3K ka 17 17 0)) with (upstairs ka);unfold upstairs,Pnx;lia|].
 split;[exact lam3_four|].
 split.
 { pose proof (@amount_value true ka 0 ltac:(lia) S2 (PL (4*S (S 0)+3)%nat ltac:(lia))) as A0.
   pose proof (@value_band_at true ka 0 _ _ ltac:(lia) S2 H A0 (conj (Z.le_refl _) (wt_mono 0 0 ltac:(lia)))) as [Lo _].
   pose proof (kap3_positive ka ltac:(lia)) as J0. pose proof lam3_four as L4.
   change (W2 ka) with (factor (upperP ka) lam2*(wt 0*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0))). rewrite <-A0.
   unfold lo3K in Lo. unfold vL. nia. }
 split.
 { intros u Hu. apply (proj2 (lin3h32_rows.mass_bridge ka _ _)). cbn [dlam d3K]. rewrite <-lam3_T. rewrite <-(wt_add 0 u).
   exact (@amount_value true ka u ltac:(lia) S2 (PL (4*S (S u)+3)%nat ltac:(lia))). }
 split.
 { intros u k v H1 H2 M. destruct (@value_tests_at true ka 0 v K7 S2 H Hd (Good u k v H1 H2 M)) as (B & La & Mt).
   split;[exact B|]. split;[|exact Mt].
   exact (proj2 (upper_land_iff (upstairs ka) _ ltac:(unfold upstairs,Pnx;lia)) La). }
 intros u1 k1 u2 k2 b c d Mb Mc Y0. exists j,j,0%nat.
 unfold lin3e580_sound.allGate,lin3e273_merge.gate.
 change (2*S (dP (d3K ka 17 17 0))+2)%nat with (extent ka).
 change (dP (d3K ka 17 17 0)) with (upstairs ka) in *.
 apply (proj1 (lin3h32_rows.mass_bridge ka _ _)) in Mb. apply (proj1 (lin3h32_rows.mass_bridge ka _ _)) in Mc.
 rewrite (Cert b c d);[reflexivity| | |exact Y0].
 - rewrite Mb. exact (mass_divW j _ _ _ J (Z.divide_mul_r _ _ _ (wt_div 0)) Hd).
 - rewrite Mc. exact (mass_divW j _ _ _ J (Z.divide_mul_r _ _ _ (wt_div 0)) Hd).
Qed.
Theorem two_rectJ ka j QM U K U' : (9<=ka<=26)%nat -> (j<=38)%nat -> certW ka j ->
 (forall Q, (Q<=QM)%nat -> RL ka Q) ->
 (4*S (S U)+3<=QM)%nat -> (4*U'+24<=QM)%nat -> (K<=U)%nat ->
 coefAt U K<=wt U' -> rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U K.
Proof.
 intros K9 J Cert PL HU HU' HK Top.
 pose proof (two_route ka j K9 J Cert) as R0.
 assert (S2:(ka+7<=@lin3h16_e511_scale.spanT true 2)%nat) by (change (@lin3h16_e511_scale.spanT true 2) with 34%nat;lia).
 pose proof (PL (4*U'+24)%nat HU') as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as Hd.
 assert (K7:(7<=ka<=31)%nat) by lia.
 apply (lin3h42_rect.rect_of _ _ _ 0%nat U K R0).
 - intros u Hu. apply (proj2 (lin3h32_rows.mass_bridge ka _ _)). cbn [dlam d3K]. rewrite <-lam3_T. rewrite <-(wt_add 0 u).
   exact (@amount_value true ka u ltac:(lia) S2 (PL (4*S (S u)+3)%nat ltac:(lia))).
 - intros u k v H1 H2 H3 M.
   assert (Good:@goodValue true ka U' v).
   { assert (M':massG (e2 ka) (W2 ka) (cfL lam3 u k) v) by exact M. apply (proj1 (lin3h32_rows.mass_bridge ka _ v)) in M'. rewrite <-(cf_coef u k H1) in M'.
     exists (coefAt u k). split;[exact M'|]. split;[|exact (coef_div u k)].
     split;[exact (coef_low u k)|]. apply (Z.le_trans _ (coefAt U K));[|exact Top].
     rewrite (cf_coef u k H1),(cf_coef U K HK). pose proof (wt_pos 0).
     apply Z.mul_le_mono_nonneg_r;[lia|]. exact (cf_rect lam3 u k U K lam3_four H1 H2 H3 HK). }
   destruct (@value_tests_at true ka U' v K7 S2 H Hd Good) as (B & La & Mt).
   split;[exact B|]. split;[|exact Mt].
   exact (proj2 (upper_land_iff (upstairs ka) _ ltac:(unfold upstairs,Pnx;lia)) La).
Qed.
