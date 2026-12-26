(* lin3ya2_wlit, by hand (stage lin3ya2, B2): THE LOGARITHMS OF THE FIXED NUMBERS, ONCE FOR ALL WIDTHS.  From width 600 the bases of rows two and three are exact integers, the same at every width; their logarithms are kept with P0 = 2048 fractional bits (enough for dates of about 2000 bits, level about 1000; another P0 is one number here).
   sqs: 2^n-th power by n squarings, each kept to one bit less than the one before. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3w08_pow lin3w11_mass lin3xg8_pow lin3ya0_width lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xt5_log lin3xt5_row lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_fast lin3ya2_wlog lin3ya2_wrow lin3ya2_wtab.
Import ListNotations.
Local Open Scope Z_scope.
Fixpoint sqs (rnd:Z->fl->fl) (n:nat) (w:Z) (f:fl) : fl := match n with O => f | S n' => sqs rnd n' (w-1) (rnd w (lin3xg8_pow.sqZ 5 (fst f),snd f+snd f)) end.
Lemma sq_shape f : (lin3xg8_pow.sqZ 5 (fst f),snd f+snd f)=mulF f f. Proof. rewrite lin3xg8_pow.sqZ_ok. reflexivity. Qed.
Lemma two_S n : 2^Z.of_nat (S n)=2*2^Z.of_nat n. Proof. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma sqU_ok n : forall w x f,0<=x -> UB x f -> UB (x^2^Z.of_nat n) (sqs upW n w f).
Proof.
 induction n as [|n IH];intros w x f X H;[change (2^Z.of_nat 0) with 1;rewrite Z.pow_1_r;exact H|]. cbn [sqs]. rewrite sq_shape,two_S,Z.pow_mul_r by (try apply Z.pow_nonneg;lia).
 apply IH;[apply Z.pow_nonneg;exact X|]. rewrite Z.pow_2_r. exact (mulUW_ok w _ _ _ _ X X H H).
Qed.
Lemma sqD_ok n : forall w x f,LB x f -> LB (x^2^Z.of_nat n) (sqs dnW n w f).
Proof.
 induction n as [|n IH];intros w x f H;[change (2^Z.of_nat 0) with 1;rewrite Z.pow_1_r;exact H|]. cbn [sqs]. rewrite sq_shape,two_S,Z.pow_mul_r by (try apply Z.pow_nonneg;lia).
 apply IH. rewrite Z.pow_2_r. exact (mulDW_ok w _ _ _ _ H H).
Qed.
Definition P0n : nat := 2048.
Definition P0 : Z := Z.of_nat P0n.
Definition topL (f:fl) : Z := let g:=sqs upW P0n (P0+24) f in snd g+Z.log2 (fst g)+1.
Definition botL (f:fl) : Z := let g:=sqs dnW P0n (P0+24) f in if 1<=?fst g then snd g+Z.log2 (fst g) else 0.
Lemma topL_ok f v : 1<=fst f -> 0<=snd f -> topL f=v -> up P0 f v.
Proof.
 intros A B <-. split;[exact (conj A B)|]. unfold topL. cbv zeta. pose proof (val_pos f (conj A B)) as V.
 pose proof (sqU_ok P0n (P0+24) (val f) f ltac:(lia) (UB_self f (conj A B))) as U. set (g:=sqs upW P0n (P0+24) f) in *. clearbody g. fold P0 in U.
 assert (O:pos g). { refine (UBpos _ _ _ U). rewrite <-(Z.pow_1_l (2^P0)) by (apply Z.pow_nonneg;lia). apply Z.pow_le_mono_l. lia. }
 exact (Z.le_trans _ _ _ (proj2 U) (val_top _ (proj1 O) (proj2 O))).
Qed.
Lemma botL_ok f v : 1<=fst f -> 0<=snd f -> botL f=v -> dn P0 f v.
Proof.
 intros A B <-. split;[exact (conj A B)|]. unfold botL. cbv zeta. pose proof (val_pos f (conj A B)) as V.
 pose proof (sqD_ok P0n (P0+24) (val f) f (LB_self f (conj A B))) as U. set (g:=sqs dnW P0n (P0+24) f) in *. clearbody g. fold P0 in U. destruct U as ((_ & S) & U).
 destruct (Z.leb_spec 1 (fst g)) as [G|G].
 - pose proof (Z.log2_nonneg (fst g)). rewrite Z.max_r by lia. exact (Z.le_trans _ _ _ (val_bot _ G S) U).
 - change (2^Z.max 0 0) with 1. rewrite <-(Z.pow_1_l (2^P0)) by (apply Z.pow_nonneg;lia). apply Z.pow_le_mono_l. lia.
Qed.
(* the exact numbers of rows two and three *)
Definition u1 : fl := Eval vm_compute in lin3w48_c_w11_tests.lxU 1.
Definition u2 : fl := Eval vm_compute in lin3w48_c_w11_tests.lxU 2.
Definition d1 : fl := Eval vm_compute in lin3w48_pow.lamD 1.
Definition d2 : fl := Eval vm_compute in lin3w48_pow.lamD 2.
Definition a1L : Z := Eval vm_compute in topL u1.
Definition m1L : Z := Eval vm_compute in topL (mxU u1).
Definition b1L : Z := Eval vm_compute in botL d1.
Definition n1L : Z := Eval vm_compute in botL (muD d1).
Definition m2L : Z := Eval vm_compute in topL (mxU u2).
Definition n2L : Z := Eval vm_compute in botL (muD d2).
Local Ltac lit L := apply L;[vm_compute;discriminate|vm_compute;discriminate|].
Lemma A1L : up P0 u1 a1L. Proof. lit topL_ok. vm_cast_no_check (eq_refl a1L). Qed.
Lemma M1L : up P0 (mxU u1) m1L. Proof. lit topL_ok. vm_cast_no_check (eq_refl m1L). Qed.
Lemma B1L : dn P0 d1 b1L. Proof. lit botL_ok. vm_cast_no_check (eq_refl b1L). Qed.
Lemma N1L : dn P0 (muD d1) n1L. Proof. lit botL_ok. vm_cast_no_check (eq_refl n1L). Qed.
Lemma M2L : up P0 (mxU u2) m2L. Proof. lit topL_ok. vm_cast_no_check (eq_refl m2L). Qed.
Lemma N2L : dn P0 (muD d2) n2L. Proof. lit botL_ok. vm_cast_no_check (eq_refl n2L). Qed.
