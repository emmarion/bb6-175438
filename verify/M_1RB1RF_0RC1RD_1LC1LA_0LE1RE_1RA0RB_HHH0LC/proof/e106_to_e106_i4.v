(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c7_to_z04_vdsum d27_to_d36_late e21_to_e196_balance e25_to_e67_next e50_to_e54_e3end e56_to_e84_odd e63_to_e72_lev e68_to_e70_alg
 e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e77_to_e98_inst e98_to_e106_ev.
From L3 Require lin3e101_i4chk lin3e58_e3hand.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3perf_ta.
(* Short forms of tAz (odd level) and tAzE, KspE (even level): powers of 4 and 16 only.
   The definitions run kStop (about p / 2 rounds on numbers of 2 p bits) once per use of kOf. *)
Import lin3b1_jump lin3e16_child lin3e65_const lin3e56_memo lin3e63_step lin3e65_child lin3e67_step lin3e69_lci lin3e69_seq lin3e70_chk lin3e70_child
 lin3e70_step lin3e70_real lin3e72_num lin3e72_run lin3e76_num lin3e35_kap lin3e36_res lin3e106_ev lin3e67_lock.
Definition kc (p m0 : nat) : nat := ((p - m0 - 5) / 2 + 1)%nat.
Definition tAeC (p m0 : nat) : Z :=
  let a := aL m0 in let pz := Z.of_nat p in let F := FF (2 * p + 4) in
  let u := 4 ^ Z.of_nat (p - 1) in let Fk := 16 ^ Z.of_nat (kc p m0 - 1) in let Lm := (4 * u - 1) / 3 in
  let z := (- 22272 * Fk - 120 * u - 2310 * a - 678) / 15 in
  let EV2 := (65536 * (u * u) - 182452224 * (u * Fk) - 1505280 * (u * a) - 489216 * u - 76) / 15 in
  (22 * F ^ 2 - 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1) - 127 - 30 * F * (80 * a + 28 - 8 * pz - 30)
   + 5 * (3 * (64 * z + 416 * Lm + 8888 * a + 2714) + 3 * (EV2 - 80 * a - 26) + 2 * F + 60 * pz + 238) + 90) / 15.
Lemma div_of k x y : 0 < k -> k * x = y -> x = y / k.
Proof. intros H <-. rewrite Z.mul_comm, Z.div_mul by lia. reflexivity. Qed.
Theorem tAzE_short m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> NumL l -> LockedL m0 l -> tAzE l = tAeC (lp l) m0.
Proof.
  intros Hm He HN HL.
  destruct (lin3e72_num.tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK. destruct (hb_ok m0 l Hm He HN HL) as (_ & EFb & _).
  pose proof (YzL_all m0 l Hm He HN HL) as EY. pose proof (EV2_15 m0 l Hm He HN HL) as E2.
  destruct (atoms m0 l Hm He HN HL) as (_ & _ & A3 & _ & _ & A6 & _).
  assert (Hm1 : (1 <= m0)%nat) by lia. pose proof (kOf_val m0 l Hm1 HN HL) as Ek. fold (kc (lp l) m0) in Ek.
  apply div_of in A6; [|lia]. apply div_of in E2; [|lia].
  destruct (N15E_div (lp l) (lc l) (kOf l) (lgA l) (lgB l)) as [w E].
  unfold tAzE. rewrite E. replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia.
  unfold N15E, UcR, cntE in E. cbv zeta in E. rewrite EY, EFb, Eq, EGt, ESt, EK in E.
  unfold tAeC. cbv zeta. rewrite <- Ek, <- A6, <- E2.
  replace ((4 * 4 ^ Z.of_nat (lp l - 1) - 1) / 3) with (LN_ (lp l - 1)) by (apply div_of; (clear - A3;lia)).
  apply div_of; [(clear;lia)|]. rewrite Z.mul_add_distr_l, <- E. ring.
Qed.
Definition KspC (p m0 : nat) : Z :=
  let a := aL m0 in let u := 4 ^ Z.of_nat (p - 1) in let Fk := 16 ^ Z.of_nat (kc p m0 - 1) in
  (4096 * (u * u) - 11403264 * (u * Fk) - 122880 * (u * a) - 39936 * u - 76) / 15
  + 16 * ((- 22272 * Fk - 120 * u - 2310 * a - 678) / 15) + 104 * ((4 * u - 1) / 3) + 1944 * a + 600.
Theorem KspE_short m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> NumL l -> LockedL m0 l -> KspE m0 l = KspC (lp l) m0.
Proof.
  intros Hm He HN HL. pose proof (EV1_15 m0 l Hm He HN HL) as E1. destruct (atoms m0 l Hm He HN HL) as (_ & _ & A3 & _ & _ & A6 & _).
  assert (Hm1 : (1 <= m0)%nat) by lia. pose proof (kOf_val m0 l Hm1 HN HL) as Ek. fold (kc (lp l) m0) in Ek.
  apply div_of in A6; [|lia]. apply div_of in E1; [|lia]. unfold KspE, KspC. cbv zeta. rewrite <- Ek, <- A6, <- E1.
  replace ((4 * 4 ^ Z.of_nat (lp l - 1) - 1) / 3) with (LN_ (lp l - 1)) by (apply div_of; (clear - A3;lia)). reflexivity.
Qed.
End lin3perf_ta.

Module lin3e106_i4.
Import lin3e56_k4 lin3e54_e3end lin3e58_e3hand lin3e98_inst lin3e106_ev lin3e74_rec lin3perf_ta lin3perf_eb.
Theorem l4_ZcE : ZcE 2 lv4 (N.to_nat z3_g2) I4 = Z.of_N lin3e58_e3hand.e3_Zc.
Proof.
  pose proof real4r as (_ & HN & HL & _). unfold ZcE, ClE. rewrite (KspE_short 2 lv4 (le_n 2) eq_refl HN HL), N_nat_Z, kOf4. rewrite <- ebW_eq. apply Z.eqb_eq. vm_cast_no_check (eq_refl true).
Time Qed.
Theorem l4_LamE : LamE 2 lv4 (N.to_nat z3_g2) I4 = lin3e101_i4chk.LamC lin3e58_e3hand.e3_Zc.
Proof. unfold LamE, lin3e101_i4chk.LamC. rewrite l4_ZcE, lin3e101_i4chk.tA4_eq. reflexivity. Qed.
End lin3e106_i4.
