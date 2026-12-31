(* 2 former files, each a module of its old name. *)
From L3 Require Import e237_to_xx0_contact e318_to_i23_rows e38_to_e239_charge e39_to_w48_pow e556_to_i44_tape e726_to_xu2_inst e9_to_e16_pi
 exv_to_exv_law.
From L3 Require lin3e93_sweep.
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3exv_edge.
(* What the exact identity of lin3exv_rows gives, for every level k and every row.
   linked k i x x' : the identity between a value x at scale 4^PL k (S i) (i = 0: the root row; i = j+1: row j+2) and the value x' of the next row's
   marker 0. *)
Import lin3e38_lvl lin3e39_inst lin3e40_w4 lin3exv_law lin3exv_rows.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Local Notation Xk k i := (4^Z.of_nat (PL k (S i))).
Definition linked k i x x' : Prop :=
 0<=(lamT i-1)*x+kapT k i /\ mm (lamT i)^3*((lamT (S i)-1)*x'+kapT k (S i))=Sp (lamT i)*Gr (lamT i) (Xk k i)*((lamT i-1)*x+kapT k i).
Section Bounds.
Variables (k i:nat) (x x':Z).
Hypothesis K : (4<=k)%nat.
Hypothesis Lk : linked k i x x'.
Local Notation X := (Xk k i).
(* The same width allowance used for the price test bounds both
   offsets in the exact link. Write Y = X'/X for the ratio of widths. *)
Lemma offset j : 0<=8*kapT k j<=(lamT j-1)*Xk k j.
Proof.
 pose proof (lin3i23_rows.small_offset k j ltac:(lia)) as B.
 unfold lin3e305_room.row_scale in B.
 pose proof (lin3e305_room.kap_all k j ltac:(lia)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (Xk k j) (Z.pow_nonneg 4 _ ltac:(lia)) (lamT_ge j)).
 lia.
Qed.
Lemma price_step :
 let Y:=65536*X^3 in Y*(24*x-X)<=8*x'<=Y*(32*x+4*X).
Proof.
 destruct Lk as (V & Law). rewrite lam_S in Law.
 refine (price_band _ _ _ _ _ _ (lamT_ge i) _ (offset i) _ V Law).
 - apply (Z.pow_le_mono_r 4 0);lia.
 - pose proof (offset (S i)) as T. rewrite lam_S,(size_S k (S i)) in T.
   replace (65536*X^3*X) with (65536*X^4) by ring. exact T.
Qed.

(* The same with the width X' of the next row. A price above an eighth of the
   width pays the next row at least a quarter. A price that can call bounds
   its fee. *)
Theorem next_row : let X':=4^Z.of_nat (PL k (S (S i))) in
 (X<=8*x -> X'<=4*x') /\ (x<=15*X -> x'<=64*X').
Proof.
 intro X'. unfold X'. rewrite (size_S k (S i)). replace (65536*X^4) with (65536*X^3*X) by ring.
 pose proof price_step as B. cbv zeta in B.
 assert (Y:0<=65536*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 pose proof (Z.mul_nonneg_nonneg _ _ Y (Z.pow_nonneg 4 (Z.of_nat (PL k (S i))) ltac:(lia))) as Pos.
 split;intro H;pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y H);lia.
Qed.
End Bounds.
End lin3exv_edge.

Module lin3xf5_scan.
(* A row with no surviving marker can still be read because its final fee is bounded. *)
Import lin3e41_tow lin3e573_order lin3e659_bound.
Local Opaque wideMarker valueAt lin3e93_sweep.p4.
Lemma low_fee d r u : lin3e318_three.rapid d ->
 (valueAt d r u 0<=lin3e9_unit.AP (dP d))%Z -> lin3f27_link.feeBound d r u.
Proof.
 intros (_ & _ & _ & _ & T & _) Y. unfold lin3f27_link.feeBound.
 pose proof (lin3f27_link.p4_nonneg (dP d)). lia.
Qed.
End lin3xf5_scan.
