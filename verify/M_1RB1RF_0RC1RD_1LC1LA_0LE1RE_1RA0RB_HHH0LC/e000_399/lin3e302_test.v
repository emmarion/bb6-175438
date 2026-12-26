From L3 Require lin3e257_exit lin3e257_gate lin3e263_age lin3e27_geo lin3e290_peak lin3e290_scale lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e41_tow lin3e257_gate lin3e257_exit.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e290_scale lin3e290_peak.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fits_weight l C V n i :=
 muL l^Z.of_nat n * (l^Z.of_nat i*V) < l^Z.of_nat n * C.
Lemma div_strict a b x : 0<b -> (a/b<x <-> a<b*x).
Proof.
 intros B. split.
 - intro U. destruct (Z_lt_ge_dec a (b*x)) as [Y|N];[exact Y|].
   pose proof (Z.div_le_lower_bound a b x B ltac:(lia)). lia.
 - apply Z.div_lt_upper_bound;assumption.
Qed.
Lemma exact_fit l k M r n :
 2<=l -> (exitR l k r n<=M <->
   muL l^Z.of_nat n*vL l k r<l^Z.of_nat n*vL l k (M+1)).
Proof.
 intro L. unfold exitR.
 pose proof (Z.pow_pos_nonneg l (Z.of_nat n) ltac:(lia) ltac:(lia)) as P.
 rewrite <- (div_strict _ _ _ P).
 unfold vL at 3.
 rewrite <- (Z.lt_succ_r _ M),div_strict by lia. lia.
Qed.
Definition weight_ok d mode Q V q :=
 (0<q)%nat -> fits_weight (dlam d) (vL (dlam d) (dkap d) (dM d+1)) V
   (countAt mode (Q+(q-1))) (q-1).
Local Opaque muL vL lin3e257_jump.affineAt.
Theorem weight_criterion d mode Q r q :
 LvD d -> (fits_at d mode Q r q <->
   weight_ok d mode Q (vL (dlam d) (dkap d) r) q).
Proof.
 intro D. unfold fits_at,weight_ok,fits_weight,outR.
 rewrite (exact_fit _ _ _ _ _ (proj1 (proj2 D))),affine_value by exact D. reflexivity.
Qed.
