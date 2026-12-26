From L3 Require lin3e20_zone lin3e224_guard lin3e227_relay lin3e228_capacity lin3e228_loop lin3e238_formula lin3e259_block lin3e304_criterion lin3e305_allow lin3e305_fits lin3e305_rate lin3e305_root lin3e35_kap lin3e38_fin lin3e38_k2.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_k2 lin3e238_formula lin3e20_zone lin3e35_kap lin3e305_rate lin3e305_allow lin3e305_fits lin3e224_guard lin3e38_fin lin3e228_capacity lin3e228_loop lin3e259_block lin3e227_relay lin3e304_criterion lin3e305_root.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition linear_room A b m J j :=
 (152*J+49)*4^(S m)+3*A+20*b<=35*j+38.
Lemma bits_room A b m J j :
 linear_room A b m J j ->
 (allowance A b J 0 (S m)+1<=35*Z.of_nat j)%Z.
Proof.
 unfold linear_room,allowance,depth_unit,expense.
 change (Z.of_nat (4^0)) with 1%Z. intros H.
 apply Nat2Z.inj_le in H.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in H.
 repeat rewrite Nat2Z.inj_add in H. lia.
Qed.
Local Opaque lin3e27_geo.vL lin3e92_inv.remT.
Theorem window_periods ka A b m J j Q :
 3<=ka -> window ka (indexAt A Q) (waitingAt A Q) j ->
 linear_room A b m J j -> periods_fit ka A b m (currentR ka A Q) J.
Proof.
 intros K W L. set (i:=indexAt A Q) in *. set (t:=waitingAt A Q) in *.
 pose proof (window_checks _ _ _ _ K W) as G.
 pose proof (last_weight _ _ _ _ K G) as F.
 destruct (G 0 (Nat.le_0_l _)) as (B & M & E).
 rewrite !Nat.add_0_r in B,M,E.
 pose proof (upper_guard _ _ _ K B M E) as H.
 pose proof (upper_range _ _ H) as U.
 destruct H as (_ & R & _ & Pos).
 assert (Y:(0<=balanceAt ka i t)%Z).
 { eapply Z.le_trans;[|exact R]. unfold lo2K. lia. }
 apply scan_fits;[exact K|exact Pos|].
 refine (sufficient_bits j (kap2K ka) (balanceAt ka i t) (M2K ka)
    (4^Z.of_nat (Pnx (PK ka))) _ Y _ _ _ (allowance_pos _ _ _ _ _) (bits_room _ _ _ _ _ L) F).
 - pose proof (kap_positive ka K). lia.
 - exact (Z.le_trans _ _ _ Y U).
 - unfold M2K. pose proof (Z.pow_nonneg 4 (Z.of_nat (Pnx (PK ka))) ltac:(lia)). lia.
Qed.
