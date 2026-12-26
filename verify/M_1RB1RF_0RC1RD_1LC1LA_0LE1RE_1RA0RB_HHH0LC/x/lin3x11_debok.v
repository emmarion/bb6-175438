From L3 Require lin3e105_skel lin3e108_end lin3e20_zone lin3e227_upper lin3e35_cst lin3e35_hcr lin3e38_lvk lin3e525_tick lin3e93_sweep lin3e9_unit lin3v07_zero lin3x10_contact lin3x10_num lin3x11_debris lin3x11_debsize.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e35_hcr lin3e35_cst lin3e105_skel lin3e227_upper lin3e525_tick lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
From L3 Require Import lin3x11_debris.
Local Notation cst K := (4^Z.of_nat K)%Z.
Definition gapA P x : N := Z.to_N (3*(tollL P-x)+12).
Definition gapM P x : N := Z.to_N (lin3x10_contact.mergeGap (P-1) (lin3x10_contact.evenRest P (P-1) x+6)).
Definition runN P x g : N := Z.to_N (Z.of_N g-4-lin3x10_contact.wordCost (P-1) (lin3x10_contact.evenRest P (P-1) x+6)).
Lemma debris_runsE P x g T : 1<=P ->
 trailRuns [lin3e525_tick.sixGap P] (lin3x10_contact.mergeDebris P (P-1) x g T)=debrisRuns P (gapA P x) (gapM P x) (runN P x g) T.
Proof. intro H. unfold lin3x10_contact.mergeDebris,debrisRuns,gapA,gapM,runN,lin3e20_zone.PEof.
 replace (2*(P-1)+4) with (2*P+2) by lia. reflexivity. Qed.
Lemma rN3 g : rN g=3 <-> (Z.of_N g mod 4=3)%Z.
Proof. unfold rN. pose proof (N2Z.inj_mod g 4) as E. change (Z.of_N 4) with 4%Z in E. pose proof (N.mod_upper_bound g 4 ltac:(lia)). split;intro Q0;lia. Qed.
Lemma rN0 g : rN g=0 <-> (Z.of_N g mod 4=0)%Z.
Proof. unfold rN. pose proof (N2Z.inj_mod g 4) as E. change (Z.of_N 4) with 4%Z in E. pose proof (N.mod_upper_bound g 4 ltac:(lia)). split;intro Q0;lia. Qed.
Theorem debris_ok P x g : 128<=P -> (tollL P mod 4=0)%Z -> (x mod 4=3)%Z -> (AP P<x<tollL P)%Z ->
 (0<=lin3x10_contact.evenRest P (P-1) x)%Z -> (lin3x10_contact.evenRest P (P-1) x mod 4=2)%Z ->
 (15*lin3x10_contact.mergeOffset P (P-1) x<=112*cst (P-1))%Z ->
 (Z.of_N g mod 4=3)%Z -> (3*p4 (Pnx P)<=Z.of_N g<=32*p4 (Pnx P))%Z ->
 debrisOK P (gapA P x) (gapM P x) (runN P x g).
Proof.
 intros L T4 X4 Xb R0 R4 D G4 Gb. set (K:=P-1) in *. assert (EP:P=S K) by (unfold K;lia).
 set (z:=(lin3x10_contact.evenRest P K x+6)%Z) in *. assert (Z0:(0<=z)%Z) by (unfold z;lia).
 assert (HK:12<=K) by lia.
 assert (Zt:(z<=8*cst K)%Z) by (exact (lin3x11_debsize.rest_top K HK z D)).
 pose proof (lin3x11_debsize.gap_mod K HK z P x EP eq_refl R4) as Mm.
 pose proof (lin3x11_debsize.gap_big K HK z Z0) as Mb. pose proof (lin3x11_debsize.gap_top K HK z Z0 Zt) as Mt.
 pose proof (lin3x10_num.cost_small K z HK Z0 D) as Ct. pose proof (lin3x11_debsize.cost_low K HK z Z0) as Cl.
 pose proof (lin3x11_debsize.run_mod K HK z g) as Nm.
 pose proof (lin3x11_debsize.bnE_closed (2*K+3) ltac:(lia)) as Bn. pose proof (lin3e35_cst.kapG_le 2 (2*K+3)) as B2.
 pose proof (pow4_L (2*K+3)) as EL.
 assert (Big:(16777216<=cst K)%Z) by (change 16777216%Z with (4^12)%Z;apply Z.pow_le_mono_r;lia).
 assert (EQ:(cst (S (2*K+3))=256*(cst K*cst K))%Z).
 { replace (Z.of_nat (S (2*K+3))) with (4+(Z.of_nat K+Z.of_nat K))%Z by lia. rewrite !Z.pow_add_r by (first [clear - HK K L; lia | clear; lia | clear - K L; lia | clear - HK K; lia | lia]). reflexivity. }
 rewrite EQ in EL.
 assert (EC:(65536*(cst K*cst K)<=p4 (Pnx P))%Z).
 { rewrite p4_eq,EP. replace (Z.of_nat (Pnx (S K))) with (8+((Z.of_nat K+Z.of_nat K)+(2*Z.of_nat K+4)))%Z by (unfold Pnx;lia).
   rewrite (Z.pow_add_r 4 8),(Z.pow_add_r 4 (Z.of_nat K+Z.of_nat K)),(Z.pow_add_r 4 (Z.of_nat K)) by (first [clear - B2 Big Bn EL G4 HK K L Nm z; lia | clear; lia | clear - B2 Big Bn EL G4 K L Nm z; lia | clear - HK K; lia | lia]). change (4^8)%Z with 65536%Z.
   assert (O:(1<=4^(2*Z.of_nat K+4))%Z) by (apply (Z.pow_le_mono_r 4 0);lia).
   assert (Q:(0<=cst K*cst K)%Z) by (apply Z.mul_nonneg_nonneg;lia). (clear - B2 Big K L O Q; nia). }
 assert (E4:p4 P=(4*cst K)%Z) by (rewrite p4_eq,EP,Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 assert (X2:(16777216*cst K<=cst K*cst K)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Kb:(100*Z.of_nat K<=cst K)%Z) by (exact (lin3e38_lvk.p4_lin K ltac:(lia))).
 assert (Tb:(tollL P-AP P<=48*cst K)%Z).
 { pose proof (lin3e108_end.AP_UKg P ltac:(lia)) as U. rewrite lin3e108_end.UKg_C in U. pose proof (pow4_L P) as E.
   rewrite EP,!Nat2Z.inj_succ,!Z.pow_succ_r in E by lia. rewrite <-EP in E. unfold lin3e227_upper.tollL. lia. }
 unfold debrisOK. cbv zeta. replace (2*P+1) with (2*K+3) by lia.
 assert (Nge:(lin3v07_zero.bnE (2*K+3)<=runN P x g)%N).
 { apply N2Z.inj_le. unfold runN. fold K. fold z. rewrite Z2N.id by lia. lia. }
 assert (Ng:(Z.of_N (runN P x g-lin3v07_zero.bnE (2*K+3))=Z.of_N g-4-lin3x10_contact.wordCost K z-Z.of_N (lin3v07_zero.bnE (2*K+3)))%Z).
 { rewrite N2Z.inj_sub by exact Nge. unfold runN. fold K. fold z. rewrite Z2N.id by lia. reflexivity. }
 repeat split.
 - apply rN3. unfold gapA. rewrite Z2N.id by lia. lia.
 - unfold gapA. rewrite Z2N.id by lia. lia.
 - apply rN0. unfold gapM. fold K. fold z. rewrite Z2N.id by lia. exact Mm.
 - unfold gapM. fold K. fold z. rewrite Z2N.id by lia. lia.
 - unfold gapM. fold K. fold z. rewrite Z2N.id by lia. lia.
 - exact Nge.
 - rewrite Ng. lia.
 - rewrite Ng. lia.
 - apply rN3. exact (Nm Nge G4).
Qed.
