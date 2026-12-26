From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e16_child lin3e23_seq lin3e65_const lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require lin3e0_fastphi lin3e17_law.
From L3 Require Import lin3e29_first lin3e29_chain lin3e56_memo lin3e63_step lin3e65_tp lin3e65_child lin3e65_lock lin3e67_step lin3e69_lci lin3e69_seq lin3e69_stop lin3e69_size lin3e69_step lin3e70_chk lin3e70_child lin3e70_step lin3e70_real lin3e71_step lin3e72_num lin3e72_run lin3e76_num lin3e35_kap lin3e36_res lin3e106_ev lin3e67_lock.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* Short forms of tAz (odd level) and tAzE, KspE (even level): powers of 4 and 16 only.
   The definitions run kStop (about p / 2 rounds on numbers of 2 p bits) once per use of kOf. *)
Definition kc (p m0 : nat) : nat := ((p - m0 - 5) / 2 + 1)%nat.
Definition tAoC (p m0 : nat) : Z :=
  let a := aL m0 in let pz := Z.of_nat p in let L := LN_ p in let F := FF (2 * p + 4) in
  let z := (- (3312 + 5760 * a) * 16 ^ Z.of_nat (kc p m0) - 678 - 2310 * a) / 15 in
  let G := 24 * L + z in
  let T := 4 * (3 * L + 1) - 46 * (3 * a + 1) - 4 + 4 ^ Z.of_nat (S (S p)) - G in
  let S := EvES p (T + 2) in
  (UcR (2 * p + 4) (80 * a + 28 - 8 * pz - 30) 4
   + 5 * (3 * (pz + 2 + G + (6 * L + (6 * L - 24 - 6 * pz) / 3) + 12 * pz + 51) + 3 * (S - 80 * a - 22 - 4) + 2 * F + 24 * pz + 103)) / 15 + 6.
Theorem tAz_short m0 l : (1 <= m0)%nat -> NumL l -> LockedL m0 l -> tAz l = tAoC (lp l) m0.
Proof.
  intros Hm HN HL. destruct (G_val m0 l Hm HN HL) as [_ EG]. destruct (EvF_lv m0 l Hm HN HL) as [Ev Ecw].
  destruct (z_closed m0 l Hm HN HL (kOf l)) as [Ez _]. pose proof (kOf_val m0 l Hm HN HL) as Ek.
  destruct (Fb2_val m0 l Hm HN HL) as [EFb _]. pose proof (Yg_val m0 l Hm HN HL) as EY.
  assert (Hp : (1 <= lp l)%nat) by (destruct HN; assumption).
  pose proof (absQ_k (lp l) Hp) as Ea. pose proof (qKv_k (lp l) Hp) as Eq.
  set (z := (- (3312 + 5760 * aL m0) * 16 ^ Z.of_nat (kc (lp l) m0) - 678 - 2310 * aL m0) / 15).
  assert (Z1 : zA (lp l) (lc l) (lgA l) (lgB l) (kOf l) = z).
  { unfold z, kc. rewrite <- Ek, <- Ez. rewrite (Z.mul_comm 15), Z.div_mul by lia. reflexivity. }
  rewrite Z1 in EG.
  unfold tAz, N15f, tAoC. cbv zeta. fold z. rewrite EY, EFb, Ecw, Ea, EG. unfold TsZ. rewrite Ev, EG.
  replace (Z.of_N (lin3e22_chk.qKv (KfL (lp l)))) with ((6 * LN_ (lp l) - 24 - 6 * Z.of_nat (lp l)) / 3)
    by (rewrite <- Eq, (Z.mul_comm 3), Z.div_mul by lia; reflexivity).
  reflexivity.
Qed.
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
  replace ((4 * 4 ^ Z.of_nat (lp l - 1) - 1) / 3) with (LN_ (lp l - 1)) by (apply div_of; lia).
  apply div_of; [lia|]. rewrite Z.mul_add_distr_l, <- E. ring.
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
  replace ((4 * 4 ^ Z.of_nat (lp l - 1) - 1) / 3) with (LN_ (lp l - 1)) by (apply div_of; lia). reflexivity.
Qed.
From L3 Require Import lin3d16_seeds lin3d25_comp lin3d26_debris lin3e23_body lin3e57_fun lin3e65_tail lin3e65_use lin3e67_next lin3e70_alg lin3e70_next.
(* nextE with tAzE and kOf as arguments *)
Definition nextEk (m : nat) (l : Lv) (t : Z) (k : nat) : Lv :=
  let mr := [2%N; Z.to_N (3 + mRE (lp l) (lc l) k (lgA l) (lgB l))] ++ deb (lp l) (lc l) (lgA l) (lgB l) k ++ lTkA l in
  let n := (4 * lp l + 10)%nat in let q := (4 * lp l + 11)%nat in
  mkLv n (cstF n) (lin3s9_uo.UoQ q + zAk m) (gBk m) (WB n - 2) ([2%N; Z.to_N (t + eBz m - eAz m)] ++ mr)
    ([2%N; Z.to_N (tokB1Z m); 2%N; Z.to_N t] ++ mr) (Z.to_N (lin3s2_train.pw2 q + 1200 * aL m + 676)) (Z.to_N (WB n - 2)) 0 0.
Lemma nextE_k m l : nextE m l = nextEk m l (tAzE l) (kOf l).
Proof. reflexivity. Qed.
