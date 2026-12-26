From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e302_pure lin3e38_lvl lin3e304_many lin3e311_factor lin3e311_kappa lin3e305_transfer lin3e305_room lin3e20_zone lin3e40_w4 lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lam3 factor lamT kapT.
Lemma ceiling_ratio L H X T F :
 2<=L -> 2<=H -> 0<X -> L*X<16*T ->
 2^20*X^3*L^3*H^2<=F ->
 2*(H*(2^16*X^4))<=F*T.
Proof.
 intros A B C D E.
 assert (U:1<=L^3) by (pose proof (Z.pow_pos_nonneg L 3 ltac:(lia) ltac:(lia));lia).
 assert (V:2*H<=H^2) by nia.
 assert (G:2*H<=L^3*H^2) by (eapply Z.le_trans;[exact V|];nia).
 assert (W:X<=16*T) by nia.
 replace (2*(H*(2^16*X^4))) with (2^16*X^3*(2*H)*X) by ring.
 eapply Z.le_trans with (2^16*X^3*(L^3*H^2)*(16*T)).
 - apply Z.mul_le_mono_nonneg;[| |lia|exact W].
   + apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia].
   + apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact G].
 - replace (2^16*X^3*(L^3*H^2)*(16*T)) with (2^20*X^3*L^3*H^2*T) by ring.
   apply Z.mul_le_mono_nonneg_r;lia.
Qed.
Theorem ceiling_step k i :
 (6<=k)%nat -> kapT k i<=row_scale k i ->
 threshold k (S i)<=factor (PL k (S i)) (lamT i)*threshold k i.
Proof.
 intros K A. pose proof (threshold_room k i ltac:(lia)) as D.
 eapply Z.le_trans;[exact (threshold_bound k (S i) (next_constant k i ltac:(lia) A))|].
 unfold row_scale in D |- *.
 change (PL k (S (S i))) with (Pnx (PL k (S i))).
 rewrite quartic_size. apply (ceiling_ratio (lamT i));[apply lamT_ge|apply lamT_ge|apply Z.pow_pos_nonneg;lia|exact D|].
 rewrite lamT_S. apply factor_floor,lamT_ge.
Qed.
