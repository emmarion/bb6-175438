From L3 Require lin3e20_zone lin3e223_place lin3e238_range lin3e27_geo lin3e302_pure lin3e34_tr lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e503_direct lin3e514_deficit lin3e522_exact lin3e522_tests lin3e525_tick lin3e554_factor lin3e8_arith lin3e93_sweep lin3e9_unit lin3h15_base lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3h20_admt lin3h22_values.
From L3 Require Import lin3e8_arith.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e93_sweep lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e503_direct lin3e238_range lin3e554_factor lin3e522_tests lin3e40_l3 lin3e41_fin lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3e522_exact lin3e525_tick lin3h20_admt lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due lin3e257_exit.exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged.
Lemma last_in (l:list Z) d : l<>[] -> In (last l d) l.
Proof.
 induction l as [|x l IH];[congruence|]. intros _. destruct l as [|y l];[left;reflexivity|].
 right. exact (IH ltac:(discriminate)).
Qed.
Lemma newL_last P r rs : In (lastPaid P r rs) (newL P r rs).
Proof. unfold lastPaid. apply last_in. unfold newL. destruct (map (gOut (KR P)) rs);discriminate. Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma value_band_at ka U v c : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka (4*U+24) ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt U -> lo3K ka<=v<=M3K ka.
Proof.
 intros K S0 H E [C0 C4]. assert (K6:(6<=ka)%nat) by lia.
 pose proof (amount_band ka K S0 (prior_limit ka 24 (4*U+24) K6 ltac:(lia) H)) as [Lo _].
 pose proof (amount_mass ka K S0 (prior_limit ka 11 (4*U+24) K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U K6 H)) as [[_ Hi] _].
 pose proof (third_range ka _ ltac:(lia) (core_tiny ka K6 (prior_limit ka 24 (4*U+24) K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(amount_exact ka K S0 (prior_limit ka 11 (4*U+24) K6 ltac:(lia) H)),MA in P0.
 pose proof (triple_factor ka (core0 ka U) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 pose proof lam3_ge as G. pose proof (wt_pos 0) as W0.
 revert E MA T P0. generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E MA T P0.
 assert (Y:0<=f*m).
 { replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0). }
 replace (f*(c*m)) with (c*(f*m)) in E by ring. replace (f*(wt 0*m)) with (wt 0*(f*m)) in MA by ring.
 replace (f*(wt U*m)) with (wt U*(f*m)) in T by ring.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C0) as A0. pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C4) as A4.
 rewrite <-E in A0,A4. rewrite <-MA in A0. rewrite <-T in A4. unfold vL in A0,A4.
 split.
 - apply (Z.le_trans _ _ _ Lo). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
 - apply (fun X=>Z.le_trans _ _ _ X Hi). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
Qed.
Definition goodValue ka (U:nat) v := exists c,
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) /\
 wt 0<=c<=wt U /\ (lam2^2 | c).
Theorem value_tests_at ka U v : (7<=ka<=31)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) -> goodValue ka U v ->
 lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
 merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K S0 H Hd (c & E & C & Q).
 pose proof (value_band_at ka U v c ltac:(lia) S0 H E C) as Band.
 pose proof (value_class ka v c K E Q Hd) as Class.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (upper_tests _ (ka+7) (c3h ka) lam3 (kap3K ka) _ _ _ v H4
   (lvg3_K ka ltac:(lia)) Band Class) as [Land Merge].
 split;[exact Band|]. split;[exact Land|exact Merge].
Qed.
Lemma amount_good ka U u : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> (u<=U)%nat -> rootLimit ka (4*S (S u)+3) ->
 goodValue ka U (amountAt ka u).
Proof.
 intros K S0 HU L. exists (wt u). split;[exact (amount_value ka u K S0 L)|].
 split;[split;apply wt_mono;lia|exact (wt_div u)].
Qed.
End Line.
