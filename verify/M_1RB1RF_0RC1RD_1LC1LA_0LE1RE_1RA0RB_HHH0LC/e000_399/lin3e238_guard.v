From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e228_free lin3e228_loop lin3e236_fresh lin3e237_amount lin3e238_small lin3e238_range lin3e238_residue lin3e40_l3.
Import ListNotations.
Local Open Scope Z_scope.
Definition allows3 ka r :=
 First (ka+7) (c3h ka) lam3 (kap3K ka) (lo3K ka) r [] /\
 capS lam3 (kap3K ka) (M3K ka) r [].
Theorem guard3 ka i t rs y j :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> (240+length rs<=17*j)%nat ->
 16*Z.of_nat (length rs)+2*Z.of_nat (ka+7)+2<=4*Z.of_nat i-6-8*Z.of_nat t ->
 allows3 ka (budget3 ka (last rs 0)).
Proof.
 intros K R A W L E.
 destruct (third_range ka _ K (last_tiny ka i t rs y j K R A W L)) as ((B & D) & V).
 pose proof (third_class ka _ K (deep_class ka i t rs y _ K R A E)) as C.
 split;[exact (conj C (conj B V))|].
 unfold capS. cbn [length]. change (Z.of_nat 0) with 0.
 rewrite !Z.pow_0_r,!Z.mul_1_l. apply (vL_mono' lam3 lam3_ge). exact D.
Qed.
