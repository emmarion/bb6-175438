From L3 Require lin3e263_age lin3e27_geo lin3e290_peak lin3e302_positive lin3e302_pure lin3e302_rise lin3e302_test lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e302_pure lin3e263_age lin3e302_rise lin3e290_peak lin3e302_test lin3e302_positive.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition limit d mode Q q :=
 let l:=dlam d in let n:=countAt mode (Q+(q-1)) in
 (l^Z.of_nat n*vL l (dkap d) (dM d+1)-1) /
 (muL l^Z.of_nat n*l^Z.of_nat (q-1)).
Definition pull P l n H :=
 ((lamNext l*l^Z.of_nat n)*(H+1)-1) /
 (factor P l*muL l^Z.of_nat (n-1)).
Lemma limit_floor x a y : 0<a -> (a*x<y <-> x<=(y-1)/a).
Proof.
 intro H. split.
 - intro L. apply Z.div_le_lower_bound;lia.
 - intro L. pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) L).
   pose proof (Z.mul_div_le (y-1) a H). lia.
Qed.
Local Opaque vL lin3e257_jump.affineAt.
Lemma limit_test d mode Q r q :
 LvD d -> (0<q)%nat ->
 (fits_at d mode Q r q <-> vL (dlam d) (dkap d) r<=limit d mode Q q).
Proof.
 intros D H. rewrite weight_criterion by exact D.
 unfold weight_ok,fits_weight,limit. rewrite Z.mul_assoc.
 rewrite limit_floor.
 - tauto.
 - pose proof (proj1 (proj2 D)) as L.
   apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;try lia. unfold muL. lia.
Qed.
Theorem pull_exact P l n V H :
 2<=l -> (upward P l n V<=H <-> V<=pull P l n H).
Proof.
 intro L. unfold upward,pull.
 rewrite <- (Z.lt_succ_r _ H),div_strict.
 - apply limit_floor. apply Z.mul_pos_pos;[exact (factor_pos _ _ L)|].
   apply Z.pow_pos_nonneg;[unfold muL;lia|lia].
 - apply Z.mul_pos_pos;[pose proof (lamNext_ge _ L);lia|apply Z.pow_pos_nonneg;lia].
Qed.
