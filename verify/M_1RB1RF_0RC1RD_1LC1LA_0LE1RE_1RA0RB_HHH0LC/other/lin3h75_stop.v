From L3 Require lin3e272_lift lin3e304_many lin3e40_w4 lin3h34_lifts lin3h70_third.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e549_gate lin3e39_inst lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3e41_fin lin3e538_tests lin3e236_deposit lin3e302_pure lin3e38_lvl lin3e42_fast lin3h32_line lin3e229_hit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e580_sound lin3e267_law lin3e270_range lin3h42_rect lin3h36_four.
Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
From L3 Require Import lin3h42_nine.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Open Scope Z_scope.
Lemma third_okP ka w c c1 v v0 : (9<=ka<=17)%nat ->
 c1<=c -> (lam2^2 | c) ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seed ka)) ->
 vL (lamT 2) (kapT ka 2) v0=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c1*seed ka)) ->
 lin3e40_w4.lo4K ka<=v0 -> v<=lin3e40_w4.M4K ka ->
 okG (e4 ka w) v.
Proof.
 intros K C01 Dv M M0 Lo Hi. assert (K3:(3<=ka)%nat) by lia.
 pose proof (fourth_class ka c v K Dv M) as R.
 pose proof (unit_sign ka K) as Sg. pose proof lam4_low as L4.
 assert (B:lin3e40_w4.lo4K ka<=v<=lin3e40_w4.M4K ka).
 { split;[|exact Hi]. revert M M0 Sg. generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s M M0 Sg.
   assert (A0:v0<=v).
   { apply (vL_le (lamT 2) (kapT ka 2) v0 v c1 c (f1*(f2*s)) ltac:(lia) Sg);[rewrite M0;ring|rewrite M;ring|exact C01]. }
   lia. }
 pose proof (lin3e40_w4.lvg4_K ka K3) as L.
 assert (P4:(4<=PL ka 3)%nat) by (change (PL ka 3) with (Pnx (front3 ka));unfold Pnx;lia).
 pose proof (next_tests _ _ _ _ _ _ _ _ v P4 L B R) as [_ MT].
 split;[exact B|]. split;[|exact MT].
 destruct L as (_ & _ & _ & _ & Land & _). exact (Land _ R B).
Qed.
Lemma cf_split l U K : (K<=U)%nat -> cfL l U K*l^Z.of_nat K=muL l^Z.of_nat K*l^Z.of_nat U.
Proof.
 intro H. unfold cfL. replace (Z.of_nat U) with (Z.of_nat (U-K)+Z.of_nat K) by lia.
 rewrite Z.pow_add_r by lia. ring.
Qed.
Lemma corner_top l kp th (c0 Un v cuk cUK:Z) (U K:nat) M4 :
 2<=l -> th=vL l kp (M4+1) -> 0<=Un -> (K<=U)%nat -> cuk<=cUK -> cUK=cfL l U K ->
 priceTest l th (l^Z.of_nat U*Un) K -> vL l kp v=cuk*Un -> v<=M4.
Proof.
 intros L T U0 HK Le E Pt M. subst cUK. unfold priceTest in Pt.
 pose proof (cf_split l U K HK) as S.
 assert (Lp:0<l^Z.of_nat K) by (apply Z.pow_pos_nonneg;lia).
 assert (A:l^Z.of_nat K*(cfL l U K*Un)<l^Z.of_nat K*th).
 { replace (l^Z.of_nat K*(cfL l U K*Un)) with ((cfL l U K*l^Z.of_nat K)*Un) by ring. rewrite S.
   replace (muL l^Z.of_nat K*l^Z.of_nat U*Un) with (muL l^Z.of_nat K*(l^Z.of_nat U*Un)) by ring. exact Pt. }
 apply Z.mul_lt_mono_pos_l in A;[|exact Lp].
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ U0 Le) as B.
 assert (C:vL l kp v<vL l kp (M4+1)) by (rewrite M,<-T;lia).
 unfold vL in C. nia.
Qed.
Lemma alg6 (f1 f2 s c c0:Z) : f1*(f2*(c*c0*s))=c*(f1*(f2*(c0*s))).
Proof. ring. Qed.
Theorem three_rectP ka w c0 x U3 K3 : (9<=ka<=17)%nat ->
 lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 0<c0 -> (lam2^2 | c0) -> (K3<=U3)%nat ->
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
 { unfold W4. pose proof (unit_sign ka K) as Sg. revert Sg.
   generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
   replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
 split.
 { intros u Hu. unfold massG,W4. cbn [dlam dkap e4 d4K]. rewrite (Hx u Hu). symmetry. apply alg4. }
 split.
 { intros u k v Hk Hu Hkk M. apply Ms in M. cbn [dlam e4 d4K] in M.
   pose proof (Hx 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r in M0.
   pose proof (cf_pos (lamT 2) u k L4) as Cp. pose proof (cf_rect (lamT 2) u k U3 K3 L4 Hk Hu Hkk HK) as Ch.
   apply (third_okP ka w (cfL (lamT 2) u k*c0) (1*c0) v (x 0%nat) K);[nia|exact (Z.divide_mul_r _ _ _ D0)|exact M|exact M0|exact Lo|].
   rewrite (Hx U3 (le_n _)),alg6 in Pt. rewrite alg6 in M.
   assert (Un:0<=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c0*seed ka))).
   { pose proof (unit_sign ka K) as Sg. revert Sg.
     generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
     replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
   exact (corner_top (lamT 2) (kapT ka 2) (threshold ka 2) c0 _ v _ _ U3 K3 (lin3e40_w4.M4K ka) ltac:(lia)
     (lin3h70_third.third_threshold ka) Un HK Ch eq_refl Pt M). }
 intros u1 k1 u2 k2 b c d Mb Mc Y0.
 apply Ms in Mb. apply Ms in Mc. cbn [dlam e4 d4K] in Mb,Mc.
 pose proof (fourth_class ka _ b K (Z.divide_mul_r _ _ _ D0) Mb) as Rb.
 pose proof (fourth_class ka _ c K (Z.divide_mul_r _ _ _ D0) Mc) as Rc.
 cbn [dP dkc djc dkk e4 d4K] in Y0 |- *.
 rewrite c4h_eq in Rb,Rc.
 pose proof (lin3h34_lifts.frozen_hit ka w b c d K3' Lf Rb Rc) as G. cbv zeta in G.
 change (lin3e270_range.sizeAt ka 1) with (PL ka 3) in G.
 rewrite (hit_closed (PL ka 3) b c d (proj1 (regA_PL ka 3 K3'))) in G.
 unfold lin3e272_lift.contactWidth in G. rewrite (lin3e271_full.front_eq ka) in G.
 exists (ka+9)%nat,(S (ka+9)),w. unfold allGate. rewrite (G Y0). reflexivity.
Qed.
Local Open Scope nat_scope.
