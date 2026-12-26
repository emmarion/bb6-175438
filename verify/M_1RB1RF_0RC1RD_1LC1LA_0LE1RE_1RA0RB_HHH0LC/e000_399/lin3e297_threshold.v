From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e214_end lin3e239_charge lin3e227_upper lin3e38_sz lin3e39_sz lin3e42_fast lin3e34_tr lin3e41_tow lin3e261_birth lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma costs_positive P : RegSz P -> 0<=KR P /\ 0<=tollL P.
Proof.
 intro R. unfold tollL. rewrite UK_R,KR_R by exact R.
 pose proof (L_A _ R). pose proof (n_A _ R). pose proof (A_big _ R). lia.
Qed.
Lemma merge_floor P M : RegA P -> 0<=M -> 200*p4 (P+P)<=MRof P M.
Proof.
 intros [R [C _]] U. unfold MRof. rewrite (psiE0_R P R C),p4plus,p4_eq.
 pose proof (proj1 (charge_limits _ R)).
 assert (0<=128*4^Z.of_nat P*M) by
    (apply Z.mul_nonneg_nonneg;[pose proof (A_big _ R);lia|exact U]).
 lia.
Qed.
Theorem birth_floor e u :
 RegA (dP e) -> 0<=dM e -> seedRoom e u ->
 200*p4 (dP e+dP e)<u.
Proof.
 intros R H [_ S0]. pose proof (merge_floor _ _ R H).
 pose proof (proj2 (costs_positive _ (proj1 R))). lia.
Qed.
