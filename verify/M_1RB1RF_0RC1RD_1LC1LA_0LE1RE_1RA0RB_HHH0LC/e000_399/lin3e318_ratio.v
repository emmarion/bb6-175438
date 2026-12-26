From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e9_unit lin3e27_geo lin3e38_sz lin3e38_lvk lin3e257_gate lin3e257_exit.
Import ListNotations.
From L3 Require Import lin3e227_upper.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cap d r j M :=
 muL (dlam d)^Z.of_nat j*vL (dlam d) (dkap d) r <=
 dlam d^Z.of_nat j*vL (dlam d) (dkap d) M.
Lemma under d r j M :
 2<=dlam d -> cap d r j M -> outR d r j<=M.
Proof.
 intros L B. unfold outR,exitR.
 set (l:=dlam d) in *. set (k:=dkap d) in *.
 assert (H:0<l^Z.of_nat j) by (apply Z.pow_pos_nonneg;lia).
 unfold cap in B. fold l k in B.
 apply Z.div_le_upper_bound;[lia|].
 pose proof (Z.div_le_upper_bound _ _ _ H B) as V. unfold vL in V |- *. nia.
Qed.
Lemma over_bound d r j M :
 2<=dlam d ->
 dlam d^Z.of_nat j*vL (dlam d) (dkap d) M <=
 muL (dlam d)^Z.of_nat j*vL (dlam d) (dkap d) r ->
 M<=outR d r j.
Proof.
 intros L B. unfold outR,exitR.
 set (l:=dlam d) in *. set (k:=dkap d) in *.
 assert (H:0<l^Z.of_nat j) by (apply Z.pow_pos_nonneg;lia).
 apply Z.div_le_lower_bound;[lia|].
 pose proof (Z.div_le_lower_bound _ _ _ H B) as V. unfold vL in V |- *. nia.
Qed.
Lemma toll_ratio P :
 RegSz P ->
 let M:=(4^Z.of_nat P-(12*Z.of_nat P+16))/4 in
 0<=M /\ M<=AP P /\ AP P<tollL P /\ tollL P<=50*M.
Proof.
 intros R M. pose proof (proj1 R) as H.
 pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 pose proof (L_A P R). unfold M,tollL. rewrite (AP_R P R),(UK_R P R). lia.
Qed.
Lemma cube_ratio l : 16<=l -> 50*l^3<=muL l^3.
Proof.
 intro L. assert (T:15*l<=4*muL l) by (unfold muL;lia).
 assert (H:(15*l)^3<=(4*muL l)^3) by (apply Z.pow_le_mono_l;lia).
 rewrite !Z.pow_mul_l in H.
 assert (0<=l^3) by (apply Z.pow_nonneg;lia). lia.
Qed.
