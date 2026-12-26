From L3 Require Import lin3e214_end.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3e9_inv lin3e276_enter.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3r_round lin3t_round lin3e233_middle lin3e233_train lin3e233_mark lin3e216_room lin3e213_train lin3h09_down lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e247_paid lin3e247_value lin3e249_guard lin3e213_contact lin3h23_wordb lin3e242_fall lin3e242_limit lin3e42_fast lin3e229_hit lin3e230_cost lin3h25_failb lin3h12_token lin3e239_cells lin3e246_mass lin3e529_amount lin3e351_mass.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Transparent hitB_any.
Lemma mul16 (a b:Z) : (16<=a)%Z -> (0<b)%Z -> (16*b<=a*b)%Z.
Proof. intros A B. apply Z.mul_le_mono_nonneg_r;lia. Qed.
Lemma mul1 (a b:Z) : (0<a)%Z -> (0<b)%Z -> (a<=a*b)%Z.
Proof. intros A B. rewrite <-(Z.mul_1_r a) at 1. apply Z.mul_le_mono_nonneg_l;lia. Qed.
Lemma hitB_upper P x g gf p b v dst l Bs u m :
 let q:=S (Pnx P) in let e:=finalSize (3+z3 q p) v in
 RegA P -> (4*x<=4^Z.of_nat P)%Z -> (0<=hitValue P x (Z.of_N g))%Z -> (thirdGap P gf<=p4 q)%Z ->
 measured_child P x g u m ->
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 hitB_any q p b v dst l Bs u m (Z.to_N (thirdGap P gf)) ->
 exists y, (p4 e<=Z.of_nat y<=11*p4 e)%Z /\ dst=exit4 e (ls l (btoks Bs)) y 0 0inf.
Proof.
 intros q e R Xb Hit Gap Meas A K T (M & y & X & amount & RX & Am & Ya & Ge & ->).
 exists y. split;[|reflexivity]. split;[exact Ge|].
 pose proof (stop_cap _ _ _ _ _ _ R Xb Hit Meas Gap) as Cap. cbv zeta in Cap. fold q in Cap.
 destruct (stop_numbers P x g gf u m Meas) as [_ E]. fold q in E. rewrite <-E in Cap.
 pose proof (fits_stop (FO q t1) u (N.to_nat m) (N.to_nat (Z.to_N (thirdGap P gf))) (or_intror eq_refl) (proj1 Meas)) as Fit.
 cbv zeta in Fit.
 pose proof (object_bound q p _ X _ (paidG p) A RX) as Ob.
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 destruct (ending_bounds5 _ _ _ K Band) as (_ & En).
 pose proof (frozen_cells v ltac:(destruct K as ((V & _) & _);exact V)) as Fz.
 unfold credit4 in Ya. fold e in Ya,En |- *. unfold size5 in En.
 assert (E1:p4 e=(16*(p4 v*p4 (3+z3 q p)))%Z).
 { unfold e,finalSize. change (p4 (S (S (v+(3+z3 q p))))=16*(p4 v*p4 (3+z3 q p)))%Z. rewrite !fourS,p4plus. ring. }
 assert (E2:p4 (3+z3 q p)=(64*p4 (z3 q p))%Z).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p))%Z. rewrite !fourS. ring. }
 pose proof (compare_p4 q (z3 q p) ltac:(unfold z3;lia)) as C1.
 pose proof (four_pos q). pose proof (four_pos v). pose proof (four_pos (z3 q p)).
 assert (V1:(16<=p4 v)%Z). { pose proof (compare_p4 2 v ltac:(destruct K as ((V & _) & _);lia)) as C. exact C. }
 rewrite fourS in Ya. pose proof (paidG_eq p) as PG.
 assert (S1:(Z.of_nat amount<=4096*p4 q+64*p4 q+Z.of_nat b+Z.of_nat (paidG p))%Z) by lia.
 set (W:=(p4 v*p4 (z3 q p))%Z) in *.
 assert (W1:(16*p4 (z3 q p)<=W)%Z) by (unfold W;exact (mul16 _ _ V1 (four_pos _))).
 assert (W2:(p4 v<=W)%Z) by (unfold W;exact (mul1 _ _ (four_pos _) (four_pos _))).
 lia.
Qed.
