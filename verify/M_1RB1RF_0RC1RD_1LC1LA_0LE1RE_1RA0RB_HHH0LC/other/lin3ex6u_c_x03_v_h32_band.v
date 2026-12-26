From L3 Require lin3h20_admt.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h17_limit.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e238_range lin3e554_factor lin3e39_inst lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e252_formula lin3e252_range lin3e302_pure lin3h32_band.
Local Open Scope Z_scope.
Lemma third_room ka c u0 U : (9<=ka<=ka)%nat -> (4*U+24<=811)%nat -> mass ka c u0 -> 0<=u0 -> 0<c ->
 2^1100*lam3*c<=wt U -> tiny4 ka u0.
Proof.
 intros K HU E U0 C0 CU. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3h17_limit.origin_small ka (4*U+24) ltac:(lia) ltac:(lia)) as H.
 pose proof (kap3_positive ka ltac:(lia)) as J.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U K6 H)) as [[_ Hi] _].
 pose proof (triple_factor ka (@lin3h20_admt.core0 true ka U) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 split;[exact U0|]. split;[exact J|].
 pose proof (m3_quarter ka) as Q4.
 unfold massAt in E. revert E T.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E T.
 assert (V1:kap3K ka<=vL lam3 (kap3K ka) u0) by (unfold vL;pose proof lam3_four;nia).
 assert (Y:0<=f*m).
 { replace (f*(c*m)) with (c*(f*m)) in E by ring. apply (proj1 (Z.mul_nonneg_cancel_l _ _ C0)). lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y CU) as A.
 replace (2^1100*lam3*c*(f*m)) with (2^1100*lam3*(f*(c*m))) in A by ring.
 replace (wt U*(f*m)) with (f*(wt U*m)) in A by ring. rewrite <-E,<-T in A. unfold vL in A at 2.
 exact (room4 _ _ _ _ _ J V1 A Hi Q4).
Qed.
