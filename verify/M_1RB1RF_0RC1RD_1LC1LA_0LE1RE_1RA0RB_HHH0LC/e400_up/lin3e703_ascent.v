From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_blocks lin3e223_place lin3e224_rear lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e222_child lin3e222_pair lin3e448_cross lin3e699_pin lin3e222_guard lin3e220_choice lin3e702_valid lin3e702_case lin3e702_fund lin3e702_merge lin3e702_range lin3e703_case lin3e703_range lin3e703_open lin3e703_carry lin3e35_kap lin3e213_train lin3e38_cyc lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition canLift k i t :=
 fourthFailure k i t /\ valOKh k (i+6) (2+S (S t)) /\ fifthBand k (i+6) (2+S (S t)).
Lemma chooses_lift k q : 7<=k -> lowerBand k q ->
 canLift k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K L. exact (conj (fourth_break k q K (lower_multiplier _ _ L))
    (conj (lower_valid k q K L) (carry_deficit k q K L))).
Qed.
Lemma carry_input k i t : 3<=k -> canLift k i t -> carryGates k i t.
Proof.
 intros K ((A & B & C & _) & V & _ & D).
 exact (extended_gates k i t K (conj A (conj B C)) D).
Qed.
Theorem ascend_lower k i t l r g :
 3<=k -> canLift k i t -> (p4 (upperP k)<=2*Z.of_nat (afterChild k g))%Z ->
 arrival_data k (i+6) (S (S t)) ->
 let w:=produced k i t in let y:=S (S t) in
 (0<signedM k (i+6) (2+y) w)%Z /\
 exists s m, carryData k i t s m /\
 before_merge k (i+6) y w l (olderGap k g r) -[tm]->+
 ascent k l (blocks k (i+6) y) s m g r.
Proof.
 intros K H G (Z0 & L & U & B) w y.
 pose proof (proj2 (carry_input k i t K H)) as C.
 destruct H as (A & V & D).
 pose proof (fourth_length k i t K A) as W.
 assert (R:shiftedBand k (i+6) (2+y)).
 { unfold y,shiftedBand. destruct D as [D E]. split;[exact D|].
   pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). lia. }
 assert (O:(ccUK k<=Z.of_nat g)%Z).
 { pose proof (four_pos (upperP k)). unfold afterChild,childWidth in G. lia. }
 destruct (lower_merge k (i+6) (2+y) l (blocks k (i+6) y) w (olderGap k g r) _ _
   K ltac:(lia) V R W Z0 L U B) as (u & x & Paid & R1).
 destruct (carry_equations k (i+6) (2+y) w u x g l (blocks k (i+6) y) r K W Paid C O)
   as (Pos & s & m & T & R2).
 split;[exact Pos|]. exists s,m. exact (conj T (progress_trans _ _ _ _ R1 R2)).
Qed.
