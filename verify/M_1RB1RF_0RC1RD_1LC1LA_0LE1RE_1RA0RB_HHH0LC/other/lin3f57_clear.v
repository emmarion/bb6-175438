From L3 Require lin3b1_jump lin3e111_marg lin3e227_upper lin3e38_sz lin3e39_inst lin3e41_tow lin3e659_bound lin3e664_prefix lin3e714_train lin3e725_tag lin3e726_digits lin3e9_inv lin3f56_lean.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_inv lin3e38_sz lin3e39_inst lin3e41_tow lin3e111_marg lin3e227_upper lin3e714_train.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 lin3e38_k2.kap2K.
From L3 Require Import lin3b1_jump lin3e659_bound lin3e664_prefix.
Local Open Scope Z_scope.
Local Opaque wideMarker.
From L3 Require Import lin3e725_tag lin3e726_digits.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope Z_scope.
Local Opaque lin3e573_order.valueAt wideMarker lin3e93_sweep.p4.
From L3 Require Import lin3f56_lean lin3e726_digits.
Local Open Scope Z_scope.
Definition scaleOK (P:nat) c (a:nat) :=
 forall y:nat,(y<=lin3e714_train.limit P)%nat -> 192*BQ y+Z.abs (9*Z.of_nat P+20+3*c)<=4^Z.of_nat a.
Theorem clear_general d r c (a cap u0:nat) :
 let P:=dP d in
 plainRow d r -> (4|dlam d) ->
 (forall t,(2*S t<=cap)%nat -> (dkap d+(dlam d-1)*c) mod mZ t=0) ->
 (2*a<=cap)%nat -> (a<=P)%nat -> (2*a<=u0)%nat -> scaleOK P c a ->
 clearOK d r u0.
Proof.
 intros P A Dv Res Cap AP U0 Sc u y P' x U Y. change P' with P in *.
 pose proof (proj1 A) as V. pose proof (proj1 (usable d r u V)) as B.
 pose proof (Nat.Div0.mul_div_le u 2).
 destruct (clock_digits d r c cap (wideMarker d r u) a u (proj1 V) Dv Res ltac:(lia) Cap) as [w W].
 fold x in W.
 pose proof (proj1 (proj2 V)) as L. change (RegSz P) in L.
 destruct (pow4_div a P AP) as [b Bq].
 pose proof (L_A P L) as G. specialize (Sc y Y).
 unfold tollL. rewrite (UK_R P L).
 set (M:=4^Z.of_nat a) in *.
 assert (E:3*(8*Z.of_N (LpN P)-3*Z.of_nat P-4-x)=(32*b-3*w)*M-(9*Z.of_nat P+20+3*c)) by lia.
 set (z:=32*b-3*w) in *.
 assert (M0:0<=M) by (unfold M;apply Z.pow_nonneg;lia).
 destruct (Z_lt_ge_dec z 0);[left|right].
 - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(lia) ltac:(lia)). lia.
 - assert (z<>0) by (intro N;rewrite N in E;lia).
   pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(lia) ltac:(lia)). lia.
Qed.
