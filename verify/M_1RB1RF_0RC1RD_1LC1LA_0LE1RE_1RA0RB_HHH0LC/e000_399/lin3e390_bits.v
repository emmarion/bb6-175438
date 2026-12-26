From L3 Require lin3e20_zone lin3e224_guard lin3e227_relay lin3e228_capacity lin3e228_loop lin3e238_formula lin3e263_age lin3e27_geo lin3e283_age lin3e304_prefix lin3e305_rate lin3e305_room lin3e305_root lin3e305_transfer lin3e311_small lin3e312_test lin3e35_kap lin3e38_fin lin3e38_k2 lin3e390_weights lin3e40_w4.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_k2 lin3e227_relay lin3e228_loop lin3e263_age lin3e283_age.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e40_w4 lin3e304_prefix lin3e305_room lin3e305_transfer lin3e305_rate lin3e311_small lin3e312_test lin3e305_root lin3e224_guard lin3e228_capacity lin3e35_kap lin3e20_zone lin3e38_fin lin3e238_formula lin3e390_weights.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint covers i h z Q q E {struct h} : Prop :=
 let m:=source z in
 4 + 2*Z.of_nat (countAt m (Q+(q-1))%nat) + 38*depth_unit i*Z.of_nat (q-1)%nat <= E /\
 match h with
 | O=>True
 | S k=>(0<countAt m Q)%nat /\
        covers (S i) k (over z) (age z Q) (q/4)%nat
          (E-129*depth_unit i-2*Z.of_nat (countAt m Q))
 end.
Lemma covers_nonneg i h z Q q E : covers i h z Q q E -> 0<=E.
Proof.
 intro H. assert (P:0<=38*depth_unit i*Z.of_nat (q-1)%nat) by
   (apply Z.mul_nonneg_nonneg;[pose proof (depth_pos i);lia|lia]).
 destruct h;cbn [covers] in H;lia.
Qed.
Local Opaque lin3e39_inst.lamT row_scale pass_weight depth_unit.
Lemma local_bits ka i mode Q q E V :
 (3<=ka)%nat -> 0<=V -> 2^E*V<=row_scale ka i ->
 4+2*Z.of_nat (countAt mode (Q+(q-1))%nat)+38*depth_unit i*Z.of_nat (q-1)%nat<=E ->
 local_price ka i mode Q V q.
Proof.
 intros K P W L H.
 refine (price_small ka i _ _ V E (38*depth_unit i) K P _ _ L W).
 - pose proof (depth_pos i). lia.
 - pose proof (multiplier_size i). pose proof (lamT_ge i). lia.
Qed.
Local Transparent pass_weight.
Theorem cover_prices ka i h z Q q E V :
 (3<=ka)%nat -> covers i h z Q q E ->
 0<=V -> 2^E*V<=row_scale ka i ->
 dated_prices ka i h z Q V q.
Proof.
 intro K. revert i z Q q E V. induction h as [|h IH];intros i z Q q E V H P W.
 - exact (local_bits _ _ _ _ _ _ _ K P W (proj1 H)).
 - destruct H as (L & M & Next). split.
   + exact (local_bits _ _ _ _ _ _ _ K P W L).
   + refine (IH _ _ _ _ _ _ Next _ _).
     * apply weight_nonneg;[apply lamT_ge|exact P].
     * eapply transfer_step;[exact M|exact P|exact (covers_nonneg _ _ _ _ _ _ Next)| |exact W]. lia.
Qed.
Local Opaque vL lin3e92_inv.remT.
Lemma feed_bits ka i t j E :
 (3<=ka)%nat -> window ka i t j -> 0<=E -> E+1<=35*Z.of_nat j ->
 let V:=vL lam2 (kap2K ka) (balanceAt ka i t) in
 0<=V /\ 2^E*V<=row_scale ka 0.
Proof.
 intros K W B L V.
 pose proof (window_checks _ _ _ _ K W) as G.
 pose proof (last_weight _ _ _ _ K G) as F.
 destruct (G 0%nat (Nat.le_0_l _)) as (C & M & D).
 rewrite !Nat.add_0_r in C,M,D.
 pose proof (upper_guard _ _ _ K C M D) as H.
 pose proof (upper_range _ _ H) as U.
 destruct H as (_ & R & _ & Pos). split;[exact Pos|].
 assert (Y:0<=balanceAt ka i t).
 { eapply Z.le_trans;[|exact R]. unfold lo2K. lia. }
 refine (sufficient_bits j (kap2K ka) (balanceAt ka i t) (M2K ka)
    (4^Z.of_nat (Pnx (PK ka))) _ Y _ _ _ B L F).
 - pose proof (kap_positive ka K). lia.
 - exact (Z.le_trans _ _ _ Y U).
 - unfold M2K. pose proof (Z.pow_nonneg 4 (Z.of_nat (Pnx (PK ka))) ltac:(lia)). lia.
Qed.
