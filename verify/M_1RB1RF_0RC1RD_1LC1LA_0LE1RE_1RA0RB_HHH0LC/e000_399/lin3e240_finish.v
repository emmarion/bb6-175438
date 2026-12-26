From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e93_frz lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e240_count lin3e213_train lin3e240_guard lin3e116_abs lin3e240_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition trainValue4 q p I := trv p (wakeV q p I).
Definition out4 q p g I : sst :=
 (K1,[0%nat],(2+(p+q))%nat,16*trainValue4 q p I+16-Z.of_nat g).
Lemma train_bounds q p I : scales4 q p -> within4 q I ->
 let J:=trainValue4 q p I in
 bres J=2%nat /\ p4 (p+q)<=3*J /\ J<=4*p4 (p+q).
Proof.
 intros S0a H J.
 destruct (wake_guards _ _ _ S0a H) as (P & _ & _ & _ & _ & _ & L & U).
 destruct (wake_space _ _ S0a) as (_ & D & _).
 pose proof (trv_formula p (wakeV q p I)) as E. fold (trainValue4 q p I) J in E.
 split;[unfold J,trainValue4;destruct p;[lia|apply bres_trv]|].
 rewrite p4plus.
 assert (G:4<=p4 p) by (pose proof (scale_square p (proj1 S0a));nia).
 clear - G E D U L.
 revert E D U L G. generalize (wakeV q p I),(p4 p),(p4 q). intros x a b E D U L G.
 assert (A: a*(2*x)>=a*b) by (apply Z.le_ge;apply Z.mul_le_mono_nonneg_l;lia).
 assert (B: a*x<=a*(4*b)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C: a*(64*a)<=a*b) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M: 4*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 ring_simplify in A. ring_simplify in B. ring_simplify in C. ring_simplify in E. lia.
Qed.
Lemma behind4 q p I g : scales4 q p -> within4 q I ->
 StepOKC (awake q p I) (fbehind p g) (length (fbL p g)) (out4 q p g I).
Proof.
 intros H M.
 destruct (wake_guards _ _ _ H M) as (_ & _ & _ & _ & _ & _ & Gate & _).
 pose proof (train4 q p _ H Gate) as T.
 pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 destruct (train_bounds _ _ _ H M) as (B & A & _).
 assert (V:vend (phase4 (p+q) (trainValue4 q p I)) false (N.of_nat g)=Some (out4 q p g I)).
 { unfold vend,phase4. cbv zeta. rewrite B.
   assert (L:0<=lval [0%nat] (p+q) (trainValue4 q p I)).
   { unfold lval. change (hv [0%nat]) with 0. pose proof (four_pos (p+q)). lia. }
   rewrite (proj2 (Z.leb_le _ _) L). unfold out4. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia. reflexivity. }
 pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
