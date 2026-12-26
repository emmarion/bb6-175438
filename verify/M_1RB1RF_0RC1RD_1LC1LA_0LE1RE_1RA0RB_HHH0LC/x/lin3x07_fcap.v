From BusyCoq Require TM.
From L3 Require lin3e703_balance lin3e704_size.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_blocks lin3e223_place lin3e224_rear lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e222_child lin3e222_pair lin3e448_cross lin3e699_pin lin3e222_guard lin3e220_choice lin3e702_fund lin3e703_open lin3e703_carry lin3e35_kap lin3e213_train lin3e38_cyc lin3e713_pol lin3e713_cap lin3e224_balance lin3e37_lean lin3e224_guard lin3e38_sz lin3e38_l1c lin3e27_law lin3e93_sweep lin3e713_outer lin3v04_base lin3e701_range.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mergeLift k i t :=
 fourthFailure k i t /\ valOKh k (i+6) (2+S (S t)) /\ deficit k (i+6) (2+S (S t))<=20*4^Z.of_nat (PK k).
Lemma lift_input k i t : (3<=k)%nat -> mergeLift k i t -> carryGates k i t.
Proof.
 intros K ((A & B & C & _) & V & D). exact (extended_gates k i t K (conj A (conj B C)) D).
Qed.
Theorem ascend_full k i t l r g :
 (3<=k)%nat -> mergeLift k i t -> p4 (upperP k)<=2*Z.of_nat (afterChild k g) ->
 arrival_data k (i+6) (S (S t)) ->
 let w:=produced k i t in let y:=S (S t) in
 0<signedM k (i+6) (2+y) w /\
 exists s m, carryData k i t s m /\
 before_merge k (i+6) y w l (olderGap k g r) -[tm]->+
 ascent k l (blocks k (i+6) y) s m g r.
Proof.
 intros K H G Data w y.
 pose proof (proj2 (lift_input k i t K H)) as C.
 destruct H as (A & V & D).
 pose proof (lin3e702_fund.fourth_length k i t K A) as W.
 assert (O:ccUK k<=Z.of_nat g).
 { pose proof (four_pos (upperP k)). unfold afterChild,childWidth in G. lia. }
 destruct (base_merge k (i+6) y K V Data ltac:(pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)); change (2+y)%nat with (2+S (S t))%nat;lia)
   l w (olderGap k g r) W) as (u & x & P1 & P2 & P3 & _ & R1).
 destruct (lin3e703_carry.carry_equations k (i+6) (2+y) w u x g l (blocks k (i+6) y) r K W
   (conj P1 (conj P2 P3)) C O) as (Pos & s & m & T & R2).
 split;[exact Pos|]. exists s,m. exact (conj T (progress_trans _ _ _ _ R1 R2)).
Qed.
Theorem lift_ceiling k i t :
 (3<=k)%nat -> mergeLift k i t ->
 let x:=remT k i (2+t) in
 outputPsi k x+5*outputMass k x+60<=15*(64*p4 (upperP k)).
Proof.
 intros K H x. pose proof (lift_input k i t K H) as C.
 pose proof (input_delta _ _ _ K C) as D.
 pose proof (proj2 (proj2 (base_rem k i t K (proj1 C)))) as M.
 destruct H as (_ & _ & F). unfold deficit in F.
 change (S (S (2+t))) with (2+S (S t))%nat in M. rewrite M in F.
 unfold outputPsi,outputMass,CD.
 rewrite p4_eq,raised_power,(FF_A k K).
 replace (Z.of_nat (2*PK k+3)) with (2*Z.of_nat (PK k)+3) by lia.
 apply enough_gap.
 - exact (lin3e38_sz.A_big _ (regP k K)).
 - pose proof (n_A _ (regP k K)). lia.
 - unfold x. lia.
 - exact (merge_cap k K).
 - fold x in D. lia.
Qed.
Theorem lift_cap k i t s m :
 (3<=k)%nat -> mergeLift k i t -> carryData k i t s m ->
 (L6K k<=bigToken s m-2)%N /\ Z.of_N (bigToken s m-2)<=64*p4 (upperP k).
Proof.
 intros K H C. pose proof (lift_input k i t K H) as G.
 pose proof (lift_ceiling k i t K H) as X. cbv zeta in X.
 destruct (lin3e703_balance.base_data _ _ _ _ _ K G C) as (Pay & Z0 & _).
 split;[exact (lin3e704_size.big_gap k _ Pay)|].
 assert (P:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia). lia.
Qed.
