From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e34_tr lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e228_free lin3e228_loop lin3e236_fresh lin3e243_affine lin3e243_tiny lin3e237_amount lin3e238_range lin3e238_residue lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_guard.
Local Open Scope Z_scope.
Theorem shift_guard ka i t rs y j n :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> (240+100*n+length rs<=17*j)%nat ->
 16*Z.of_nat (length rs)+2*Z.of_nat (ka+7)+2<=4*Z.of_nat i-6-8*Z.of_nat t ->
 allows3 ka (shift3 ka n (budget3 ka (last rs 0))).
Proof.
 intros K R A W L E. rewrite <-budget_shift by exact K.
 destruct (third_range ka _ K (scaled_tiny ka i t rs y j n K R A W L)) as ((B & D) & V).
 assert (H:(mZ (ka+7) | vL lam2 (kap2K ka) (origin3 ka n (last rs 0)))).
 { rewrite scaled_origin. apply Z.divide_mul_r. exact (deep_class ka i t rs y _ K R A E). }
 pose proof (third_class ka _ K H) as C.
 split;[exact (conj C (conj B V))|].
 unfold capS. cbn [length]. change (Z.of_nat 0) with 0.
 rewrite !Z.pow_0_r,!Z.mul_1_l. apply (vL_mono' lam3 lam3_ge). exact D.
Qed.
