From L3 Require lin3e302_positive lin3e40_w4 lin3ex6u_c_x03_v_h32_band lin3h20_admt.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h17_limit.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e238_range lin3e554_factor lin3e40_l3 lin3e39_inst lin3e237_amount lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e252_range lin3e302_pure lin3e252_amount lin3h32_band.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
From L3 Require Import lin3h36_four.
Lemma top_mass ka U' : (9<=ka<=ka)%nat -> (4*(U'+9)+24<=811)%nat ->
 let X:=budget4 ka (budget3 ka (@lin3h20_admt.core0 true ka U')) in
 vL (lamT 2) (kapT ka 2) X=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(wt U'*seed ka)) /\
 lin3e40_w4.lo4K ka<=X<=lin3e40_w4.M4K ka /\ 0<=factor (upperP ka) lam2*(wt U'*seed ka).
Proof.
 intros K HU X. assert (K6:(6<=ka)%nat) by lia. assert (K3:(3<=ka)%nat) by lia.
 pose proof (lin3h17_limit.origin_small ka (4*U'+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U' K6 H)) as [[Lo _] Sg].
 pose proof (triple_factor ka (@lin3h20_admt.core0 true ka U') ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 assert (L3:0<=lo3K ka).
 { pose proof (lvg3_T ka K3) as (_ & _ & _ & L3 & _). exact L3. }
 assert (R9:2^1100*lam3*wt U'<=wt (U'+9)).
 { rewrite (wt_add U' 9). change (Z.of_nat 9) with 9.
   apply Z.mul_le_mono_nonneg_r;[pose proof (wt_pos U');lia|exact lam3_room]. }
 pose proof (lin3ex6u_c_x03_v_h32_band.third_room ka (wt U') _ (U'+9)%nat K HU T ltac:(lia) (wt_pos U') R9) as T4.
 pose proof (fourth_range ka _ K3 T4) as [B _].
 pose proof (fourth_factor ka (budget3 ka (@lin3h20_admt.core0 true ka U')) K3) as F. cbv zeta in F.
 rewrite <-factor4L,T in F. rewrite T in Sg.
 split;[exact F|]. split;[exact B|exact Sg].
Qed.
Lemma base_sign ka : (9<=ka<=ka)%nat -> 0<=factor (upperP ka) lam2*seed ka.
Proof.
 intro K. destruct (top_mass ka 0 K ltac:(lia)) as (_ & _ & Sg). pose proof (wt_pos 0) as W0.
 revert Sg W0. generalize (factor (upperP ka) lam2),(seed ka),(wt 0). intros f s w Sg W0.
 replace (f*(w*s)) with (w*(f*s)) in Sg by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) Sg).
Qed.
Lemma unit_sign ka : (9<=ka<=ka)%nat -> 0<=factor (upstairs ka) lam3*(factor (upperP ka) lam2*seed ka).
Proof.
 intro K. pose proof (lin3e302_positive.factor_pos (upstairs ka) lam3 ltac:(pose proof lam3_sixteen;lia)).
 pose proof (base_sign ka K). apply Z.mul_nonneg_nonneg;lia.
Qed.
