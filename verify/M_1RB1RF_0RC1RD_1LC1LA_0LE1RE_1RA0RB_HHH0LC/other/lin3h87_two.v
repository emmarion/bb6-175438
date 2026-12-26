From L3 Require lin3e304_many lin3h68_price lin3h68_root lin3h70_link.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e522_tests lin3e40_l3 lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h20_admt lin3h22_values lin3e41_fin lin3e302_pure lin3h32_line lin3e522_land.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h32_rows.
Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation threshold := lin3e304_many.threshold.
Local Open Scope Z_scope.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Local Notation okG := lin3h32_line.okG.
Lemma e2_lam ka : dlam (e2 ka)=lam3.
Proof. cbn [dlam d3K]. rewrite <-lam3_T. reflexivity. Qed.
Lemma e2_kap ka : dkap (e2 ka)=kap3K ka.
Proof. cbn [dkap d3K]. rewrite <-(kap3K_T ka). reflexivity. Qed.
Lemma e2_low ka : dlo (e2 ka)=lin3e40_l3.lo3K ka.
Proof. reflexivity. Qed.
Lemma alg_e (F a b s:Z) : F*(a*(b*s))=F*((a*b)*s).
Proof. ring. Qed.
Lemma base_form ka : BL ka=factor (upperP ka) lam2*((muL lam2*lam2^2)*seed ka).
Proof. unfold lin3h68_price.basePriceL,lin3h68_root.startMassL. apply alg_e. Qed.
Lemma unit_two ka : W2 ka=BL ka.
Proof.
 rewrite base_form. unfold W2. rewrite (lin3h70_link.wt_power 0). change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma two_okP ka c v : (9<=ka<=17)%nat -> (lam2^2 | c) ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*seed ka) ->
 lin3e40_l3.lo3K ka<=v<=lin3e40_l3.M3K ka -> okG (e2 ka) v.
Proof.
 intros K Q E Band. assert (K7:(7<=ka<=31)%nat) by lia.
 pose proof (@lin3h22_values.value_class true ka v c K7 E Q (lin3h20_admt.origin_digit ka ltac:(lia))) as Class.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (lin3e522_tests.upper_tests _ (ka+7) (lin3e40_l3.c3h ka) lam3 (kap3K ka) _ _ _ v H4
   (lin3e40_l3.lvg3_K ka ltac:(lia)) Band Class) as [Land Merge].
 split;[exact Band|]. split;[|exact Merge].
 exact (proj2 (lin3e522_land.upper_land_iff (upstairs ka) _ ltac:(unfold upstairs,Pnx;lia)) Land).
Qed.
Lemma mono_vl l kap W vi vk ci ck : 1<l -> 0<=W -> ci<=ck ->
 vL l kap vi=ci*W -> vL l kap vk=ck*W -> vi<=vk.
Proof.
 unfold vL. intros L W0 C A B. assert (ci*W<=ck*W) by (apply Z.mul_le_mono_nonneg_r;assumption).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (l-1) ltac:(lia))). lia.
Qed.
Lemma top_threshold ka : threshold ka 1=vL lam3 (kap3K ka) (lin3e40_l3.M3K ka+1).
Proof. rewrite lin3h70_link.second_threshold,lam3_T,(kap3K_T ka). reflexivity. Qed.
Lemma e2_next ka : dP (e2 ka)=Pnx (upperP ka).
Proof. reflexivity. Qed.
