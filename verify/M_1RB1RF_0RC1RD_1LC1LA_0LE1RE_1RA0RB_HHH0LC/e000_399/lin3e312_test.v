From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_lvl lin3e263_age lin3e39_inst.
Import ListNotations.
From L3 Require Import lin3e290_peak lin3e302_rise lin3e302_test lin3e27_geo lin3e303_exact lin3e304_many.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition local_price ka i mode Q V q :=
 0<q -> fits_weight (lamT i) (threshold ka i) V
   (countAt mode (Q+(q-1))) (q-1).
Definition pass_weight ka i mode Q V :=
 upward (PL ka (S i)) (lamT i) (countAt mode Q) V.
Fixpoint prices_fit ka i n mode Q V q {struct n} :=
 let B:=local_price ka i mode Q V q in
 match n with
 | 0=>B
 | S k=>B /\ prices_fit ka (S i) k (older mode) (upperTime mode Q)
                   (pass_weight ka i mode Q V) (q/4)
 end.
Local Opaque dlam dP dM dkap lamT kapT PL vL.
Lemma local_equiv ka i mode Q q d r :
 LvD d -> numeric_row ka i d ->
 (fits_at d mode Q r q <->
  local_price ka i mode Q (vL (dlam d) (dkap d) r) q).
Proof.
 intros H (P & L & K & M).
 rewrite weight_criterion by exact H. unfold weight_ok,local_price,threshold.
 rewrite M,P,L,K. reflexivity.
Qed.
