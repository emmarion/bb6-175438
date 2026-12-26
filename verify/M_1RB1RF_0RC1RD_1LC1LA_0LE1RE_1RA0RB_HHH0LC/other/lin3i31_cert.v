From L3 Require lin3e272_gate lin3e272_lift lin3e272_suffix lin3e273_merge lin3e28_crit.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e28_cert lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h17_limit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e42_fast lin3h30_ladder lin3e40_l3 lin3e39_inst lin3e271_full lin3e20_zone lin3e9_inv lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_gate lin3h20_admt lin3h22_values lin3h22_general lin3e516_digit lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e252_formula lin3e302_pure lin3e38_lvl lin3e42_fast lin3h32_line lin3e522_land lin3e229_hit lin3e534_size.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e580_sound lin3e267_law lin3h40_row lin3h32_rows lin3h42_rect lin3h42_nine.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3e35_kap lin3e39_inst lin3e482_checkwin lin3e28_cert lin3e507_bill lin3e516_digit lin3e9_inv.
Local Open Scope Z_scope.
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation rowRoute := lin3h40_row.rowRoute.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation extent := lin3e534_size.extent.
Definition certW (ka j:nat) : Prop := forall b c d,
 (mZ j | 15*vL lam3 (kap3K ka) b) -> (mZ j | 15*vL lam3 (kap3K ka) c) ->
 0<=hitY (upstairs ka) b c d ->
 winC (extent ka) j j 0 (Z.to_N (hitY (upstairs ka) b c d) mod 4^N.of_nat (S j))=true.
Lemma mass_divW j c F s : (j<=38)%nat -> (lam2^2 | c) -> (lin3e93_sweep.p4 23 | 15*s) -> (mZ j | 15*(F*(c*s))).
Proof.
 intros J [q Q] [z Z0]. rewrite Q.
 assert (L2:lam2^2=1086683238481*lin3e93_sweep.p4 16) by reflexivity.
 assert (Q2:lin3e93_sweep.p4 39=lin3e93_sweep.p4 16*lin3e93_sweep.p4 23) by reflexivity.
 assert (Q1:lin3e93_sweep.p4 39=4^Z.of_nat (38-j)*mZ j).
 { unfold mZ. rewrite <-Z.pow_add_r by lia. rewrite lin3e93_sweep.p4_eq. f_equal. lia. }
 rewrite L2. exists (F*q*1086683238481*z*4^Z.of_nat (38-j)).
 transitivity (F*q*1086683238481*z*lin3e93_sweep.p4 39).
 - rewrite Q2. replace (15*(F*(q*(1086683238481*lin3e93_sweep.p4 16)*s))) with (F*q*1086683238481*lin3e93_sweep.p4 16*(15*s)) by ring.
   rewrite Z0. ring.
 - rewrite Q1. ring.
Qed.
Theorem two_route ka j : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j ->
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
Theorem two_rectJ ka j QM U K U' : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j ->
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
Lemma cert_of ka j (cz u y:Z) (n:N) : (3<=ka)%nat -> (S j<=upstairs ka)%nat -> (2*S j<=PbK ka)%nat ->
 c3z ka mod mZ j=cz -> Z.of_nat (upstairs ka)=u -> N.of_nat (extent ka)=n ->
 (-15*u-26-5*cz) mod lin3e93_sweep.p4 (S j)=y -> wquick n j j 0 (Z.to_N y)=true -> certW ka j.
Proof.
 intros K3 Tall Room Cl EU EN EY W b c d Hb Hc Y.
 assert (B:b mod mZ j=cz).
 { rewrite <-Cl. exact (proj2 (class_divides j lam3 (kap3K ka) (c3z ka) b (hres3_K ka j K3 Room) multiplier_coprime) Hb). }
 assert (C:c mod mZ j=cz).
 { rewrite <-Cl. exact (proj2 (class_divides j lam3 (kap3K ka) (c3z ka) c (hres3_K ka j K3 Room) multiplier_coprime) Hc). }
 assert (M:mZ j=lin3e93_sweep.p4 (S j)) by (unfold mZ;rewrite lin3e93_sweep.p4_eq;reflexivity).
 rewrite M in B,C.
 assert (P:0<lin3e93_sweep.p4 (S j)) by (rewrite lin3e93_sweep.p4_eq;apply Z.pow_pos_nonneg;lia).
 pose proof (hit_low (upstairs ka) (S j) b c d Tall) as H.
 assert (R:hitY (upstairs ka) b c d mod lin3e93_sweep.p4 (S j)=y).
 { rewrite H. pose proof (Z.div_mod b (lin3e93_sweep.p4 (S j)) ltac:(lia)) as Eb.
   pose proof (Z.div_mod c (lin3e93_sweep.p4 (S j)) ltac:(lia)) as Ec. rewrite B in Eb. rewrite C in Ec.
   rewrite EU.
   replace (-15*u-26-b-4*c) with (-15*u-26-5*cz+(-(b/lin3e93_sweep.p4 (S j))-4*(c/lin3e93_sweep.p4 (S j)))*lin3e93_sweep.p4 (S j))
     by (revert Eb Ec;generalize (b/lin3e93_sweep.p4 (S j)),(c/lin3e93_sweep.p4 (S j)),(lin3e93_sweep.p4 (S j));clear;intros;lia).
   rewrite Z_mod_plus_full. exact EY. }
 assert (E:(Z.to_N (hitY (upstairs ka) b c d) mod 4^N.of_nat (S j)=Z.to_N y)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod,Z2N.id by exact Y.
   rewrite Z2N.id by (rewrite <-R;apply Z.mod_pos_bound;exact P).
   replace (Z.of_N (4^N.of_nat (S j))) with (lin3e93_sweep.p4 (S j));[exact R|].
   rewrite lin3e93_sweep.p4_eq,N2Z.inj_pow,nat_N_Z. reflexivity. }
 rewrite E,numeric_width,EN. exact W.
Qed.
Lemma p0_seventeen : Z.of_nat (P0K 17)=131712330407.
Proof. unfold P0K. rewrite N_nat_Z. reflexivity. Qed.
Theorem seventeen_cert : certW 17 25.
Proof.
 pose proof p0_seventeen as P0.
 eapply (cert_of 17 25 _ 4214794573096 _ 8429589146196%N).
 - lia.
 - unfold upstairs,lin3e223_place.upperP,Pnx. lia.
 - unfold PbK. lia.
 - vm_compute. reflexivity.
 - unfold upstairs,lin3e223_place.upperP,Pnx,PK. lia.
 - unfold lin3e534_size.extent,upstairs,lin3e223_place.upperP,Pnx,PK. lia.
 - vm_compute. reflexivity.
 - vm_compute. reflexivity.
Qed.
Lemma width_seventeen : N.of_nat (lin3e272_lift.contactWidth 17)=33718356584788%N.
Proof.
 pose proof p0_seventeen as H.
 unfold lin3e272_lift.contactWidth. rewrite (lin3e271_full.front_eq 17). cbn [lin3e38_lvl.PL]. unfold Pnx,PK. lia.
Qed.
Lemma lifts_seventeen : lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth 17) (17+9) 0 (lin3e267_law.target 17 1).
Proof.
 intros a H. unfold lin3e272_gate.frozenGate,lin3e272_suffix.freezeB,lin3e28_crit.crB4,lin3e28_crit.crB. rewrite width_seventeen.
 assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
