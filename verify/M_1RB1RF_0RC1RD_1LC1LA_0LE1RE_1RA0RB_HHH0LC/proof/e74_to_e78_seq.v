(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d26_to_e65_const e22_aend_to_aend e22_to_e55_even
 e25_to_e74_c0 e27_to_e28_merge e29_to_e67_alg e36_to_e78_old e55_to_e63_step e56_to_e57_ev e67_to_e72_word e72_to_e74_stk e72_to_e76_stop
 e74_to_e84_seq e78_to_e79_pop m1_to_m2_reent.
From L3 Require lin3e76_res.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_seq.
Import lin3e56_memo lin3e72_ind lin3e22_stop.
Definition winsN (n jw : nat) : bool := winsB (lp (seqL n)) (n + 6) jw (n + 3) ((jw + 2) / 2).
Definition jwN (n : nat) : nat := if Nat.even n then (n + 7)%nat else (n + 6)%nat.
Section Seq.
Variable n : nat.
Local Notation p := (lp (seqL n)).
Lemma winsN_eq jw : winsN n jw = true -> winsB p (S n + 5) jw (S n + 2) ((jw + 2) / 2) = true.
Proof. unfold winsN. replace (S n + 5)%nat with (n + 6)%nat by lia. replace (S n + 2)%nat with (n + 3)%nat by lia. exact (fun H => H). Qed.
End Seq.
End lin3e74_seq.

Module lin3e75_word.
Import lin3k_phi lin3s7_blk lin3e15_cross lin3e22_climb lin3e22_fam lin3e22_stop lin3e69_stop lin3e72_word.
Local Open Scope N_scope.
Local Notation pA := lin3k_phi.pA.
Local Notation X k i := (xs (x0Kap k) (DKap k) i).
Lemma e75_p16_pos h : 1 <= 16 ^ N.of_nat h.
Proof. pose proof (N.pow_nonzero 16 (N.of_nat h) ltac:(lia)). lia. Qed.
Lemma e75_p4_pos h : 1 <= 4 ^ N.of_nat h.
Proof. pose proof (N.pow_nonzero 4 (N.of_nat h) ltac:(lia)). lia. Qed.
Lemma e75_p4_add a b : 4 ^ N.of_nat (a + b) = 4 ^ N.of_nat a * 4 ^ N.of_nat b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Lemma e75_p16_add a b : 16 ^ N.of_nat (a + b) = 16 ^ N.of_nat a * 16 ^ N.of_nat b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Lemma e75_p4_2 t : 4 ^ N.of_nat (2 * t) = 16 ^ N.of_nat t.
Proof. replace (N.of_nat (2 * t)) with (2 * N.of_nat t) by lia. rewrite N.pow_mul_r. reflexivity. Qed.
Lemma e75_p4_4h h c : 4 ^ N.of_nat (4 * h + c) = 16 ^ N.of_nat h * 16 ^ N.of_nat h * 4 ^ N.of_nat c.
Proof.
  replace (4 * h + c)%nat with (2 * h + 2 * h + c)%nat by lia.
  rewrite (e75_p4_add (2 * h + 2 * h) c), (e75_p4_add (2 * h) (2 * h)), (e75_p4_2 h). reflexivity.
Qed.
Lemma e75_p4_odd h : 4 ^ N.of_nat (S (2 * h)) = 4 * 16 ^ N.of_nat h.
Proof. rewrite Nat2N.inj_succ, N.pow_succ_r', (e75_p4_2 h). reflexivity. Qed.
Lemma e75_TvD n v : Tv (repeat pD n ++ v) = Tv v.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat app Tv tdg]. rewrite IH. lia. Qed.
Lemma e75_TvC n : 3 * Tv (repeat pC n) + 4 = 4 ^ N.of_nat (S n).
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [repeat Tv tdg]. rewrite repeat_length.
  rewrite (Nat2N.inj_succ (S n)), N.pow_succ_r'. lia.
Qed.
Lemma e75_gdbC n v : gdb v = true -> gdb (repeat pC n ++ v) = true.
Proof. intro H. induction n as [|n IH]; [exact H|]. cbn [repeat app]. apply gdb_cons; [right; left; reflexivity | exact IH]. Qed.
Lemma e75_gdbDB t : gdb (rp pD pB t) = true.
Proof. pose proof (gdb_rpDB t [] eq_refl) as H. rewrite app_nil_r in H. exact H. Qed.
Definition Base (p k0 jw : nat) : Prop :=
  (2 <= k0)%nat /\ (k0 <= jw)%nat /\ (2 * k0 + jw <= p)%nat /\ 4 * N.of_nat (2 * p + 1) + 7 <= 4 ^ N.of_nat k0.
Lemma winA_y p k0 jw x u y v : Base p k0 jw -> x = Tv (u ++ y :: v) -> S (length v) = jw -> y <> pA ->
  gdb (y :: v) = true -> winA p k0 jw x = true.
Proof.
  intros (B1 & B2 & B3 & B4) -> <- Hy Hg. destruct (gdb_ok _ Hg) as (HN & _ & Hb).
  destruct (win_low u y v HN Hy) as [E1 E2].
  unfold winA. rewrite (proj2 (Nat.leb_le _ _) B1), (proj2 (Nat.leb_le _ _) B2), (proj2 (Nat.leb_le _ _) B3),
    (proj2 (N.leb_le _ _) B4), Tv_mod4, E2, E1, Hb. reflexivity.
Qed.
Lemma winA_D p k0 jw x u m w : Base p k0 jw -> x = Tv (u ++ repeat pD m ++ w) -> (length w < jw)%nat ->
  (jw <= length w + m)%nat -> gdb w = true -> winA p k0 jw x = true.
Proof.
  intros HB -> H1 H2 Hg. set (c := (jw - length w - 1)%nat).
  apply (winA_y p k0 jw _ (u ++ repeat pD (m - S c)) pD (repeat pD c ++ w)); [exact HB | | | discriminate | ].
  - f_equal. rewrite <- app_assoc. f_equal. change (pD :: repeat pD c ++ w) with (repeat pD (S c) ++ w).
    rewrite app_assoc, <- repeat_app. f_equal. f_equal. lia.
  - rewrite length_app, repeat_length. lia.
  - exact (gdb_repD (S c) w Hg).
Qed.
Lemma X_of k i w : 15 * Tv w = cKap k * 16 ^ N.of_nat i + DKap k -> X k i = Tv w.
Proof. intro H. pose proof (xs_closed k i). lia. Qed.
Lemma X0 k : (3 <= k)%nat -> x0Kap k = Tv ([pA] ++ repeat pC (k - 2) ++ [pB; pA]).
Proof.
  intro Hk. pose proof (x0Kap_15 k) as E. unfold cKap, DKap in E.
  rewrite Tv_app, (Tv_app (repeat pC (k - 2))), length_app, repeat_length. cbn [length].
  replace (k - 2 + 2)%nat with k by lia.
  pose proof (e75_TvC (k - 2)) as C. replace (S (k - 2)) with (k - 1)%nat in C by lia.
  pose proof (Nat2N.inj_succ (k - 1)) as S1. replace (S (k - 1)) with k in S1 by lia.
  assert (P : 4 ^ N.of_nat k = 4 * 4 ^ N.of_nat (k - 1)) by (rewrite S1, N.pow_succ_r'; reflexivity).
  change (Tv [pA]) with 12. change (Tv [pB; pA]) with 44. change (4 ^ N.of_nat 2) with 16.
  set (T := Tv (repeat pC (k - 2))) in *. set (M := 4 ^ N.of_nat (k - 1)) in *. set (PP := 4 ^ N.of_nat k) in *.
  clearbody T M PP. lia.
Qed.
Definition rest (k i : nat) : list ps := repeat pC (k - 2 * i - 1) ++ [pB; pA] ++ rp pD pB i.
Lemma rest_len k i : (2 * i + 1 <= k)%nat -> length (rest k i) = S k.
Proof. intro H. unfold rest. rewrite !length_app, repeat_length, rp_len. cbn [length]. lia. Qed.
Lemma rest_gdb k i : (1 <= i)%nat -> gdb (rest k i) = true.
Proof.
  intro H. unfold rest. apply e75_gdbC. destruct i as [|i]; [lia|]. cbn [rp app gdb]. rewrite e75_gdbDB. reflexivity.
Qed.
Lemma Tv_rest k i : (2 * i + 1 <= k)%nat -> 15 * Tv (rest k i) + 8 = 80 * 4 ^ N.of_nat k + 348 * 16 ^ N.of_nat i.
Proof.
  intro H. unfold rest. rewrite Tv_app, (Tv_app [pB; pA]), length_app, rp_len. cbn [length].
  replace (2 + 2 * i)%nat with (2 * S i)%nat by lia. rewrite (e75_p4_2 (S i)), (e75_p4_2 i), Nat2N.inj_succ, N.pow_succ_r'.
  change (Tv [pB; pA]) with 44.
  pose proof (e75_TvC (k - 2 * i - 1)) as C. replace (S (k - 2 * i - 1)) with (k - 2 * i)%nat in C by lia.
  pose proof (e75_p4_add (k - 2 * i) (2 * i)) as P. replace (k - 2 * i + 2 * i)%nat with k in P by lia. rewrite (e75_p4_2 i) in P.
  pose proof (Tv_DB i) as A0.
  set (T := Tv (repeat pC (k - 2 * i - 1))) in *. set (M := 4 ^ N.of_nat (k - 2 * i)) in *. set (PP := 4 ^ N.of_nat k) in *.
  set (Q := 16 ^ N.of_nat i) in *. set (D := Tv (rp pD pB i)) in *. clearbody T M PP Q D. subst M. rewrite P. lia.
Qed.
Lemma Xreg k i : (1 <= i)%nat -> (2 * i + 1 <= k)%nat -> X k i = Tv ([pB] ++ repeat pD (2 * i - 1) ++ rest k i).
Proof.
  intros Hi Hk. apply X_of. rewrite Tv_app, e75_TvD, length_app, repeat_length, (rest_len k i Hk).
  replace (2 * i - 1 + S k)%nat with (k + 2 * i)%nat by lia. rewrite (e75_p4_add k (2 * i)), (e75_p4_2 i).
  change (Tv [pB]) with 8. pose proof (Tv_rest k i Hk) as R. unfold cKap, DKap. pose proof (e75_p4_pos k).
  set (PP := 4 ^ N.of_nat k) in *. set (Q := 16 ^ N.of_nat i) in *. set (T := Tv (rest k i)) in *. clearbody PP Q T. lia.
Qed.
Lemma Tv_top m mid t : Tv ([pB] ++ repeat pD m ++ mid ++ rp pD pB t)
  = 8 * 4 ^ N.of_nat (m + (length mid + 2 * t)) + 16 ^ N.of_nat t * Tv mid + Tv (rp pD pB t).
Proof.
  rewrite Tv_app, e75_TvD, (Tv_app mid), !length_app, repeat_length, rp_len, (e75_p4_2 t). change (Tv [pB]) with 8. lia.
Qed.
Lemma Xe2 h : (1 <= h)%nat -> X (2 * h) h = Tv ([pB] ++ repeat pD (2 * h - 2) ++ [pC; pA] ++ rp pD pB h).
Proof.
  intro Hh. apply X_of. rewrite Tv_top. cbn [length]. pose proof (Tv_DB h) as A0. unfold cKap, DKap.
  replace (2 * h - 2 + (2 + 2 * h))%nat with (4 * h + 0)%nat by lia. rewrite e75_p4_4h, (e75_p4_2 h).
  change (4 ^ N.of_nat 0) with 1. change (Tv [pC; pA]) with 28.
  pose proof (e75_p16_pos h) as Hpos. set (HH := 16 ^ N.of_nat h) in *. set (D := Tv (rp pD pB h)) in *. clearbody HH D. lia.
Qed.
Lemma Xe0 h : (1 <= h)%nat -> X (2 * h) (h + 1) = Tv ([pB] ++ repeat pD (2 * h - 2) ++ [pC; pC; pA; pB] ++ rp pD pB h).
Proof.
  intro Hh. apply X_of. rewrite Tv_top. cbn [length]. pose proof (Tv_DB h) as A0. unfold cKap, DKap.
  replace (2 * h - 2 + (4 + 2 * h))%nat with (4 * h + 2)%nat by lia. rewrite e75_p4_4h, (e75_p4_2 h), (e75_p16_add h 1).
  change (4 ^ N.of_nat 2) with 16. change (16 ^ N.of_nat 1) with 16. change (Tv [pC; pC; pA; pB]) with 376.
  pose proof (e75_p16_pos h) as Hpos. set (HH := 16 ^ N.of_nat h) in *. set (D := Tv (rp pD pB h)) in *. clearbody HH D. lia.
Qed.
Lemma Xem2 h : (1 <= h)%nat ->
  X (2 * h) (h + 2) = Tv ([pB] ++ repeat pD (2 * h - 2) ++ [pC; pC; pA; pD; pA; pB] ++ rp pD pB h).
Proof.
  intro Hh. apply X_of. rewrite Tv_top. cbn [length]. pose proof (Tv_DB h) as A0. unfold cKap, DKap.
  replace (2 * h - 2 + (6 + 2 * h))%nat with (4 * h + 4)%nat by lia. rewrite e75_p4_4h, (e75_p4_2 h), (e75_p16_add h 2).
  change (4 ^ N.of_nat 4) with 256. change (16 ^ N.of_nat 2) with 256. change (Tv [pC; pC; pA; pD; pA; pB]) with 5944.
  pose proof (e75_p16_pos h) as Hpos. set (HH := 16 ^ N.of_nat h) in *. set (D := Tv (rp pD pB h)) in *. clearbody HH D. lia.
Qed.
Lemma Xo1 h : (1 <= h)%nat ->
  X (S (2 * h)) (h + 1) = Tv ([pB] ++ repeat pD (S (2 * h) - 2) ++ [pC; pB] ++ rp pD pB (h + 1)).
Proof.
  intro Hh. apply X_of. rewrite Tv_top. cbn [length]. pose proof (Tv_DB (h + 1)) as A0. unfold cKap, DKap.
  replace (S (2 * h) - 2 + (2 + 2 * (h + 1)))%nat with (4 * h + 3)%nat by lia.
  rewrite e75_p4_4h, (e75_p4_odd h), (e75_p16_add h 1) in *.
  change (4 ^ N.of_nat 3) with 64. change (16 ^ N.of_nat 1) with 16 in *. change (Tv [pC; pB]) with 24.
  pose proof (e75_p16_pos h) as Hpos. set (HH := 16 ^ N.of_nat h) in *. set (D := Tv (rp pD pB (h + 1))) in *. clearbody HH D. lia.
Qed.
Lemma Xom1 h : (1 <= h)%nat ->
  X (S (2 * h)) (h + 2) = Tv ([pB] ++ repeat pD (S (2 * h) - 2) ++ [pC; pC; pA; pC] ++ rp pD pB (h + 1)).
Proof.
  intro Hh. apply X_of. rewrite Tv_top. cbn [length]. pose proof (Tv_DB (h + 1)) as A0. unfold cKap, DKap.
  replace (S (2 * h) - 2 + (4 + 2 * (h + 1)))%nat with (4 * h + 5)%nat by lia.
  rewrite e75_p4_4h, (e75_p4_odd h), (e75_p16_add h 1), ?(e75_p16_add h 2) in *.
  change (4 ^ N.of_nat 5) with 1024. change (16 ^ N.of_nat 1) with 16 in *. change (16 ^ N.of_nat 2) with 256.
  change (Tv [pC; pC; pA; pC]) with 372.
  pose proof (e75_p16_pos h) as Hpos. set (HH := 16 ^ N.of_nat h) in *. set (D := Tv (rp pD pB (h + 1))) in *. clearbody HH D. lia.
Qed.
Lemma Xom3 h : (1 <= h)%nat ->
  X (S (2 * h)) (h + 3) = Tv ([pB] ++ repeat pD (S (2 * h) - 2) ++ [pC; pC; pA; pD; pA; pC] ++ rp pD pB (h + 1)).
Proof.
  intro Hh. apply X_of. rewrite Tv_top. cbn [length]. pose proof (Tv_DB (h + 1)) as A0. unfold cKap, DKap.
  replace (S (2 * h) - 2 + (6 + 2 * (h + 1)))%nat with (4 * h + 7)%nat by lia.
  rewrite e75_p4_4h, (e75_p4_odd h), (e75_p16_add h 1), ?(e75_p16_add h 3) in *.
  change (4 ^ N.of_nat 7) with 16384. change (16 ^ N.of_nat 1) with 16 in *. change (16 ^ N.of_nat 3) with 4096.
  change (Tv [pC; pC; pA; pD; pA; pC]) with 5940.
  pose proof (e75_p16_pos h) as Hpos. set (HH := 16 ^ N.of_nat h) in *. set (D := Tv (rp pD pB (h + 1))) in *. clearbody HH D. lia.
Qed.
Lemma w_reg p k0 jw k i : Base p k0 jw -> (2 <= i)%nat -> (2 * i + 1 <= k)%nat -> (k + 2 <= jw)%nat ->
  (jw <= k + 2 * i)%nat -> winA p k0 jw (X k i) = true.
Proof.
  intros HB Hi Hk H1 H2. rewrite (Xreg k i ltac:(lia) Hk).
  apply (winA_D p k0 jw _ [pB] (2 * i - 1) (rest k i) HB eq_refl); [rewrite rest_len by exact Hk; lia | rewrite rest_len by exact Hk; lia |].
  apply rest_gdb. lia.
Qed.
Lemma w_1e p k0 k : Base p k0 (k + 3) -> (3 <= k)%nat -> winA p k0 (k + 3) (X k 1) = true.
Proof.
  intros HB Hk. rewrite (Xreg k 1 ltac:(lia) ltac:(lia)).
  apply (winA_y p k0 (k + 3) _ [] pB (repeat pD 1 ++ rest k 1) HB eq_refl); [| discriminate |].
  - rewrite length_app, rest_len by lia. cbn [repeat length]. lia.
  - cbn [repeat app]. apply gdb_cons; [right; right; reflexivity|]. apply gdb_cons; [left; reflexivity|]. apply rest_gdb. lia.
Qed.
Lemma w_1o p k0 k : Base p k0 (k + 4) -> (3 <= k)%nat -> winA p k0 (k + 4) (X k 1) = true.
Proof.
  intros HB Hk. rewrite (Xreg k 1 ltac:(lia) ltac:(lia)).
  apply (winA_D p k0 (k + 4) _ [] 1 ([pB] ++ repeat pD (2 * 1 - 1) ++ rest k 1) HB).
  - symmetry. exact (e75_TvD 1 _).
  - rewrite !length_app, rest_len by lia. cbn [repeat length Nat.mul Nat.add Nat.sub]. lia.
  - rewrite !length_app, rest_len by lia. cbn [repeat length Nat.mul Nat.add Nat.sub]. lia.
  - cbn [repeat app Nat.mul Nat.add Nat.sub]. apply gdb_cons; [right; right; reflexivity|]. apply gdb_cons; [left; reflexivity|].
    apply rest_gdb. lia.
Qed.
Lemma we_2 p k0 h : Base p k0 (2 * h + 3) -> (2 <= h)%nat -> winA p k0 (2 * h + 3) (X (2 * h) h) = true.
Proof.
  intros HB Hh. rewrite (Xe2 h ltac:(lia)).
  apply (winA_D p k0 _ _ [pB] (2 * h - 2) ([pC; pA] ++ rp pD pB h) HB eq_refl).
  - rewrite length_app, rp_len. cbn [length]. lia.
  - rewrite length_app, rp_len. cbn [length]. lia.
  - destruct h as [|h]; [lia|]. cbn [rp app gdb]. rewrite e75_gdbDB. reflexivity.
Qed.
Lemma we_0 p k0 h : Base p k0 (2 * h + 3) -> (2 <= h)%nat -> winA p k0 (2 * h + 3) (X (2 * h) (h + 1)) = true.
Proof.
  intros HB Hh. rewrite (Xe0 h ltac:(lia)).
  apply (winA_y p k0 _ _ ([pB] ++ repeat pD (2 * h - 2) ++ [pC]) pC ([pA; pB] ++ rp pD pB h) HB); [| | discriminate |].
  - f_equal. rewrite <- !app_assoc. reflexivity.
  - rewrite length_app, rp_len. cbn [length]. lia.
  - destruct h as [|h]; [lia|]. cbn [rp app gdb]. rewrite e75_gdbDB. reflexivity.
Qed.
Lemma we_m2 p k0 h : Base p k0 (2 * h + 3) -> (2 <= h)%nat -> winA p k0 (2 * h + 3) (X (2 * h) (h + 2)) = true.
Proof.
  intros HB Hh. rewrite (Xem2 h ltac:(lia)).
  apply (winA_y p k0 _ _ ([pB] ++ repeat pD (2 * h - 2) ++ [pC; pC; pA]) pD ([pA; pB] ++ rp pD pB h) HB); [| | discriminate |].
  - f_equal. rewrite <- !app_assoc. reflexivity.
  - rewrite length_app, rp_len. cbn [length]. lia.
  - destruct h as [|h]; [lia|]. cbn [rp app gdb]. rewrite e75_gdbDB. reflexivity.
Qed.
Lemma wo_1 p k0 h : Base p k0 (2 * h + 5) -> (1 <= h)%nat -> winA p k0 (2 * h + 5) (X (S (2 * h)) (h + 1)) = true.
Proof.
  intros HB Hh. rewrite (Xo1 h Hh).
  apply (winA_D p k0 _ _ [pB] (S (2 * h) - 2) ([pC; pB] ++ rp pD pB (h + 1)) HB eq_refl).
  - rewrite length_app, rp_len. cbn [length]. lia.
  - rewrite length_app, rp_len. cbn [length]. lia.
  - cbn [app gdb]. rewrite e75_gdbDB. reflexivity.
Qed.
Lemma wo_m1 p k0 h : Base p k0 (2 * h + 5) -> (1 <= h)%nat -> winA p k0 (2 * h + 5) (X (S (2 * h)) (h + 2)) = true.
Proof.
  intros HB Hh. rewrite (Xom1 h Hh).
  apply (winA_y p k0 _ _ ([pB] ++ repeat pD (S (2 * h) - 2) ++ [pC]) pC ([pA; pC] ++ rp pD pB (h + 1)) HB); [| | discriminate |].
  - f_equal. rewrite <- !app_assoc. reflexivity.
  - rewrite length_app, rp_len. cbn [length]. lia.
  - cbn [app gdb]. rewrite e75_gdbDB. reflexivity.
Qed.
Lemma wo_m3 p k0 h : Base p k0 (2 * h + 5) -> (1 <= h)%nat -> winA p k0 (2 * h + 5) (X (S (2 * h)) (h + 3)) = true.
Proof.
  intros HB Hh. rewrite (Xom3 h Hh).
  apply (winA_y p k0 _ _ ([pB] ++ repeat pD (S (2 * h) - 2) ++ [pC; pC; pA]) pD ([pA; pC] ++ rp pD pB (h + 1)) HB); [| | discriminate |].
  - f_equal. rewrite <- !app_assoc. reflexivity.
  - rewrite length_app, rp_len. cbn [length]. lia.
  - cbn [app gdb]. rewrite e75_gdbDB. reflexivity.
Qed.
Definition w1of (c k : nat) : list ps := repeat pD c ++ [pA] ++ repeat pC (k - 2).
Lemma w1of_len c k : (2 <= k)%nat -> length (w1of c k) = (c + k - 1)%nat.
Proof. intro H. unfold w1of. rewrite !length_app, !repeat_length. cbn [length]. lia. Qed.
Lemma w1of_gdb c k : (3 <= k)%nat -> gdb (pD :: w1of c k ++ [pB; pA; pD]) = true.
Proof.
  intro H. apply gdb_cons; [left; reflexivity|]. unfold w1of. rewrite <- app_assoc. apply gdb_repD. rewrite <- app_assoc.
  replace (k - 2)%nat with (S (k - 3)) by lia. cbn [repeat app gdb].
  rewrite (e75_gdbC (k - 3) [pB; pA; pD] eq_refl). reflexivity.
Qed.
Lemma okGS_C m v : forall l sl, okGS v = Some (l, sl) -> exists l' sl', okGS (repeat pC m ++ v) = Some (l', sl') /\ sl <= sl'.
Proof.
  induction m as [|m IH]; intros l sl E; [exists l, sl; split; [exact E | lia]|].
  destruct (IH l sl E) as (l1 & s1 & E1 & H1). exists (4 * l1 + 1), (s1 + 2 * l1). split; [|lia].
  cbn [repeat app okGS]. rewrite E1. reflexivity.
Qed.
Lemma okGS_D m v : forall l sl, okGS v = Some (l, sl) -> exists l' sl', okGS (repeat pD m ++ v) = Some (l', sl').
Proof.
  induction m as [|m IH]; intros l sl E; [exists l, sl; exact E|].
  destruct (IH l sl E) as (l1 & s1 & E1). exists (4 * l1 + 1), (s1 + 3 * l1).
  cbn [repeat app okGS]. rewrite E1. reflexivity.
Qed.
Lemma okGS_x0 c k : (3 <= k)%nat ->
  exists l sl, okGS ((pD :: w1of c k) ++ [pA; pDp]) = Some (l, sl) /\ 3 * 4 ^ N.of_nat (S k) <= sl.
Proof.
  intro Hk. unfold w1of. cbn [app]. rewrite <- !app_assoc. cbn [app].
  destruct (okGS_C (k - 2) [pA; pDp] 21 3 eq_refl) as (l1 & s1 & E1 & H1).
  assert (E2 : okGS (pA :: repeat pC (k - 2) ++ [pA; pDp]) = Some (4 * l1 + 1, s1 - 1)).
  { change (okG1 pA (okGS (repeat pC (k - 2) ++ [pA; pDp])) = Some (4 * l1 + 1, s1 - 1)). rewrite E1. cbn [okG1].
    destruct (N.leb_spec 1 s1); [reflexivity | lia]. }
  destruct (okGS_D c _ _ _ E2) as (l3 & s3 & E3).
  exists (4 * l3 + 1), (s3 + 3 * l3). split.
  { change (okG1 pD (okGS (repeat pD c ++ pA :: repeat pC (k - 2) ++ [pA; pDp])) = Some (4 * l3 + 1, s3 + 3 * l3)).
    rewrite E3. reflexivity. }
  destruct (okGS_ok _ _ _ E3) as (_ & _ & El & _).
  rewrite length_app, repeat_length in El. cbn [length] in El. rewrite length_app, repeat_length in El. cbn [length] in El.
  pose proof (lin3e28_cert.p4_le_Lp (c + S (k - 2 + 2))) as HL. rewrite <- El in HL.
  assert (HM : 4 ^ N.of_nat (S k) <= 4 ^ N.of_nat (c + S (k - 2 + 2))) by (apply N.pow_le_mono_r; lia).
  lia.
Qed.
Lemma win0_tail w1 p :
  match rev (w1 ++ [pB; pA]) with
  | pA :: pB :: rw1 =>
      match lin3e15_cross.okGS (rev rw1 ++ [pA; pDp]) with Some (_, sl) => N.of_nat (S p) <=? sl | None => false end
  | _ => false
  end = match lin3e15_cross.okGS (w1 ++ [pA; pDp]) with Some (_, sl) => N.of_nat (S p) <=? sl | None => false end.
Proof. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. Qed.
Lemma win0_ok p k0 jw k c : Base p k0 jw -> (3 <= k)%nat -> jw = (S c + S k)%nat ->
  N.of_nat (S p) <= 3 * 4 ^ N.of_nat (S k) -> win0 p k0 jw (x0Kap k) = true.
Proof.
  intros (B1 & B2 & B3 & B4) Hk -> Hp.
  remember (w1of c k) as w1 eqn:Ew.
  assert (EX : x0Kap k = Tv (pD :: w1 ++ [pB; pA])).
  { rewrite (X0 k Hk). subst w1. unfold w1of. rewrite <- !app_assoc. symmetry. exact (e75_TvD (S c) _). }
  assert (G : gdb ((pD :: w1 ++ [pB; pA]) ++ [pD]) = true).
  { cbn [app]. rewrite <- app_assoc. subst w1. exact (w1of_gdb c k Hk). }
  destruct (gdb_ok _ G) as (HN & _ & Hb). pose proof (proj1 (proj1 (NF_app _ _) HN)) as HNV.
  assert (LV : length (pD :: w1 ++ [pB; pA]) = (S c + S k)%nat).
  { cbn [length]. rewrite length_app. subst w1. rewrite w1of_len by lia. cbn [length]. lia. }
  assert (E1 : lowW (Tv (pD :: w1 ++ [pB; pA])) (S c + S k) = pD :: w1 ++ [pB; pA]).
  { rewrite <- LV. apply lowW_Tv. exact HNV. }
  assert (E2 : (Tv (pD :: w1 ++ [pB; pA]) / 4 ^ N.of_nat (S c + S k)) mod 4 = 0).
  { pose proof (Tv_digit [] pD (w1 ++ [pB; pA])) as D. cbn [app tdg] in D.
    replace (S (length (w1 ++ [pB; pA]))) with (S c + S k)%nat in D by (cbn [length] in LV; lia). exact D. }
  assert (E3 : lowW (4 * Tv (pD :: w1 ++ [pB; pA])) (S c + S k + 1) = (pD :: w1 ++ [pB; pA]) ++ [pD]).
  { replace (4 * Tv (pD :: w1 ++ [pB; pA])) with (Tv ((pD :: w1 ++ [pB; pA]) ++ [pD]))
      by (rewrite Tv_app; change (Tv [pD]) with 0; change (4 ^ N.of_nat (length [pD])) with 4; lia).
    replace (S c + S k + 1)%nat with (length ((pD :: w1 ++ [pB; pA]) ++ [pD])) by (rewrite length_app, LV; cbn [length]; lia).
    apply lowW_Tv. exact HN. }
  unfold win0. rewrite EX, E3, Hb, E1, E2, Tv_mod4.
  rewrite (proj2 (Nat.leb_le _ _) B1), (proj2 (Nat.leb_le _ _) B2), (proj2 (Nat.leb_le _ _) B3), (proj2 (N.leb_le _ _) B4).
  change (pD :: w1 ++ [pB; pA]) with ((pD :: w1) ++ [pB; pA]). rewrite (win0_tail (pD :: w1) p).
  subst w1. destruct (okGS_x0 c k Hk) as (l & sl & E & Hs). rewrite E.
  cbn [N.eqb negb andb]. apply N.leb_le. lia.
Qed.
Theorem wins_even h p k0 : (2 <= h)%nat -> Base p k0 (2 * h + 3) -> N.of_nat (S p) <= 3 * 4 ^ N.of_nat (S (2 * h)) ->
  winsB p k0 (2 * h + 3) (2 * h) (h + 2) = true.
Proof.
  intros Hh HB Hp. unfold winsB.
  rewrite (win0_ok p k0 (2 * h + 3) (2 * h) 1 HB ltac:(lia) ltac:(lia) Hp).
  replace (Nat.leb (S (2 * h + 3)) (2 * (h + 2))) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite andb_true_r. cbn [andb]. apply forallb_forall. intros i Hi. apply in_seq in Hi.
  destruct (Nat.eq_dec i 1) as [->|N1].
  { replace (2 * h + 3)%nat with (2 * h + 3)%nat by lia. apply (w_1e p k0 (2 * h) HB). lia. }
  destruct (Nat.le_gt_cases i (h - 1)) as [Hle|Hgt].
  { apply (w_reg p k0 (2 * h + 3) (2 * h) i HB); lia. }
  assert (Hc : i = h \/ i = (h + 1)%nat \/ i = (h + 2)%nat) by lia.
  destruct Hc as [->|[->| ->]]; [apply we_2 | apply we_0 | apply we_m2]; assumption.
Qed.
Theorem wins_odd h p k0 : (1 <= h)%nat -> Base p k0 (2 * h + 5) -> N.of_nat (S p) <= 3 * 4 ^ N.of_nat (S (S (2 * h))) ->
  winsB p k0 (2 * h + 5) (S (2 * h)) (h + 3) = true.
Proof.
  intros Hh HB Hp. unfold winsB.
  rewrite (win0_ok p k0 (2 * h + 5) (S (2 * h)) 2 HB ltac:(lia) ltac:(lia) Hp).
  replace (Nat.leb (S (2 * h + 5)) (2 * (h + 3))) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite andb_true_r. cbn [andb]. apply forallb_forall. intros i Hi. apply in_seq in Hi.
  destruct (Nat.eq_dec i 1) as [->|N1].
  { replace (2 * h + 5)%nat with (S (2 * h) + 4)%nat by lia. apply w_1o; [|lia].
    replace (S (2 * h) + 4)%nat with (2 * h + 5)%nat by lia. exact HB. }
  destruct (Nat.le_gt_cases i h) as [Hle|Hgt].
  { apply (w_reg p k0 (2 * h + 5) (S (2 * h)) i HB); lia. }
  assert (Hc : i = (h + 1)%nat \/ i = (h + 2)%nat \/ i = (h + 3)%nat) by lia.
  destruct Hc as [->|[->| ->]]; [apply wo_1 | apply wo_m1 | apply wo_m3]; assumption.
Qed.
End lin3e75_word.

Module lin3e75_all.
Import lin3e65_const lin3e69_seq lin3e56_memo lin3e72_ind lin3e72_join lin3e74_seq lin3e75_word.
Lemma e75_lin n : (N.of_nat n + 1 <= 4 ^ N.of_nat n)%N.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.
Lemma seq_sizes n : forall jw, (n + 6 <= jw)%nat -> (jw <= n + 7)%nat ->
  Base (lp (seqL n)) (n + 6) jw /\ (N.of_nat (S (lp (seqL n))) <= 3 * 4 ^ N.of_nat (n + 4))%N.
Proof.
  intros jw J1 J2. destruct (memo_seq_closed n) as (_ & HN & HL & _).
  pose proof (lev_pa (S n) (seqL n) ltac:(lia) HN HL) as Pa.
  pose proof (lev_a4 (S n) (seqL n) ltac:(lia) HN HL) as A4.
  pose proof (e75_lin n) as Ln.
  assert (Hq : Z.of_N (4 ^ N.of_nat n) = 4 ^ Z.of_nat n) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in A4 by lia.
  assert (E6 : (4 ^ N.of_nat (n + 6) = 4096 * 4 ^ N.of_nat n)%N).
  { replace (n + 6)%nat with (6 + n)%nat by lia. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. }
  assert (E4 : (4 ^ N.of_nat (n + 4) = 256 * 4 ^ N.of_nat n)%N).
  { replace (n + 4)%nat with (4 + n)%nat by lia. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. }
  unfold Base. rewrite E6, E4.
  set (q := (4 ^ N.of_nat n)%N) in *. set (qz := 4 ^ Z.of_nat n) in *. set (a := aL (S n)) in *. set (p := lp (seqL n)) in *.
  clearbody q qz a p. repeat split; lia.
Qed.
Theorem wins_all n : winsN n (jwN n) = true.
Proof.
  unfold winsN, jwN. destruct (Nat.even n) eqn:Ev.
  - apply Nat.even_spec in Ev. destruct Ev as [h' Eh].
    destruct (seq_sizes n (n + 7) ltac:(lia) ltac:(lia)) as [HB Hp].
    replace ((n + 7 + 2) / 2)%nat with (h' + 1 + 3)%nat by (rewrite Eh; apply Nat.div_unique with 1%nat; lia).
    replace (n + 3)%nat with (S (2 * (h' + 1))) by lia. replace (n + 7)%nat with (2 * (h' + 1) + 5)%nat in * by lia.
    apply wins_odd; [lia | exact HB |]. replace (S (S (2 * (h' + 1)))) with (n + 4)%nat by lia. exact Hp.
  - assert (Od : Nat.odd n = true) by (unfold Nat.odd; rewrite Ev; reflexivity).
    apply Nat.odd_spec in Od. destruct Od as [h' Eh].
    destruct (seq_sizes n (n + 6) ltac:(lia) ltac:(lia)) as [HB Hp].
    replace ((n + 6 + 2) / 2)%nat with (h' + 2 + 2)%nat by (rewrite Eh; apply Nat.div_unique with 1%nat; lia).
    replace (n + 3)%nat with (2 * (h' + 2))%nat by lia.
    assert (EJ : (2 * (h' + 2) + 3)%nat = (n + 6)%nat) by lia.
    pose proof (wins_even (h' + 2) (lp (seqL n)) (n + 6) ltac:(lia)) as W. rewrite EJ in W.
    replace (S (2 * (h' + 2))) with (n + 4)%nat in W by lia. exact (W HB Hp).
Qed.
End lin3e75_all.

Module lin3e77_rold.
Import lin3e23_body lin3e23_seq lin3e65_lock lin3e69_easy lin3e69_seq lin3e56_memo lin3e63_step lin3e74_cyc lin3e69_stop lin3e76_gap lin3e76_res
 lin3e36_res lin3e29_chain lin3e71_step lin3e22_stop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Fixpoint oldM (ka p g0 : nat) (R0 : side) (j : nat) : side :=
  match j with
  | O => R0
  | S j' => lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(match j' with O => g0 | S _ => 4 + N.to_nat (GK ka j') end) *> oldM ka p g0 R0 j'
  end.
#[local] Set Default Proof Using "All".
Section Rold.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Variables (jw j0 : nat) (Fb0 : N) (R0 : side).
Hypothesis HW : winsB p (m0 + 5) jw (m0 + 2) j0 = true.
Hypothesis HG : Good m0 l 0 Fb0.
Local Notation g0 := (Z.to_nat (gapZ p c K (m0 + 2) gA gB Fb0 0)).
Lemma RS_old j : (j <= k)%nat -> RS p gAn gBn (xqN (m0 + 2)) 0 Fb0 R0 j = oldM ka p g0 R0 j.
Proof.
  pose proof HR as (_ & HN & HL & HNA). pose proof HN as (Hp & HgA & HgB & HC).
  pose proof (k_le m0 l Hm HN HL) as KL. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  pose proof (RS_gap p c K (m0 + 2) gA gB (lNA l) 0 (m0 + 5) jw j0 k Fb0 Hp HgA HgB HC (kOK_KfL p Hp) HW ltac:(lia) ltac:(lia) ltac:(lia)
                (body_real m0 l Hm HN HL HNA Fb0 HG) R0) as HRG.
  induction j as [|j IH]; intro Hj; [reflexivity|].
  rewrite (HRG j ltac:(lia)), (IH ltac:(lia)). cbn [oldM]. do 2 f_equal.
  destruct j as [|i]; [reflexivity|]. rewrite (gap_nat m0 l Hm HN HL Fb0 i ltac:(lia)). reflexivity.
Qed.
Theorem RoldS_struct s : (1 <= s)%nat -> (s <= k)%nat ->
  RoldS p c K (m0 + 2) gA gB Fb0 s 4 R0 = [S0]^^(N.to_nat (GK ka s)) *> oldM ka p g0 R0 s.
Proof.
  intros H1 H2. pose proof HR as (_ & HN & HL & _). unfold RoldS. rewrite (RS_old s H2).
  replace s with (S (s - 1)) at 1 by lia. rewrite (gap_nat m0 l Hm HN HL Fb0 (s - 1) ltac:(lia)).
  replace (S (s - 1)) with s by lia. do 2 f_equal. lia.
Qed.
Theorem RoldO_struct : Nat.odd m0 = true ->
  RoldO m0 l Fb0 R0 = [S0]^^(N.to_nat (GK ka (i0K ka - 1))) *> oldM ka p g0 R0 (i0K ka - 1).
Proof.
  intro Ho. pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (_ & I4 & IK).
  unfold RoldO. apply RoldS_struct; lia.
Qed.
Theorem RoldE_struct : (2 <= m0)%nat -> Nat.even m0 = true ->
  RoldE m0 l Fb0 R0 = [S0]^^(N.to_nat (GK ka (i0K ka - 1))) *> oldM ka p g0 R0 (i0K ka - 1).
Proof.
  intros H2 He. pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l H2 He HN HL) as (_ & I4 & IK & _).
  unfold RoldE. apply RoldS_struct; lia.
Qed.
End Rold.
#[local] Unset Default Proof Using.
End lin3e77_rold.

Module lin3e78_real.
Import lin3r_rules lin3r_round lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d26_debris lin3d27_death lin3e13_turn lin3e23_body lin3e23_seq
 lin3e25_body lin3e65_lock lin3e35_kap lin3e56_memo lin3e63_step lin3e74_cyc lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain lin3e16_res
 lin3e71_step lin3e22_stop lin3e78_old.
Local Open Scope Z_scope. Local Open Scope nat_scope.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation P0 := (P0K (m0 + 2)).
Variables (jw j0 : nat) (Fb0 : N) (R0 R : side) (G : nat).
Hypothesis HW : winsB p (m0 + 5) jw (m0 + 2) j0 = true.
Hypothesis HF : Fin R0.
Hypothesis HG : Good m0 l 0 Fb0.
Hypothesis HO : OldOK ka.
Hypothesis Hg0 : gapZ p c K ka gA gB Fb0 0 = (4 + Z.of_N (GK ka 0))%Z.
Hypothesis HR0 : R0 = lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(4 + G) *> R.
Hypothesis Hroom : (lin3d27_death.Kd P0 <= Z.of_nat G - lin3d25_comp.Uout P0)%Z.
Lemma SP0 : S P0 = (2 * p + 4)%nat.
Proof. pose proof HR as (_ & HN & HL & _). rewrite (P0K_real m0 l Hm HN HL). lia. Qed.
Lemma WOv_mem X : lin3m2_ahalf.WOv (2 * p + 4) *> X = D7 (Vpl (S P0)) X.
Proof. rewrite SP0, lin3e13_turn.WOv_D7. reflexivity. Qed.
Lemma oldM_memR X : forall j,
  [S0]^^(N.to_nat (GK ka j)) *> lin3e77_rold.oldM ka p (4 + N.to_nat (GK ka 0)) X j =
  memR P0 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 1 j))) ([S0]^^(N.to_nat (GK ka 0)) *> X).
Proof.
  induction j as [|j IH]; [reflexivity|].
  rewrite seq_S, rev_app_distr. change (1 + j) with (S j). cbn [rev app map memR lin3e77_rold.oldM].
  rewrite WOv_mem. do 2 f_equal.
  replace (match j with O => 4 + N.to_nat (GK ka 0) | S _ => 4 + N.to_nat (GK ka j) end) with (4 + N.to_nat (GK ka j)) by (destruct j; reflexivity).
  rewrite zeros_add. f_equal. exact IH.
Qed.
Lemma Rold_memR : (1 <= i0K ka)%nat ->
  [S0]^^(N.to_nat (GK ka (i0K ka - 1))) *>
    lin3e77_rold.oldM ka p (Z.to_nat (gapZ p c K ka gA gB Fb0 0)) R0 (i0K ka - 1) =
  memR P0 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 0 (i0K ka)))) ([S0]^^G *> R).
Proof.
  intro Hi. rewrite Hg0. replace (Z.to_nat (4 + Z.of_N (GK ka 0))) with (4 + N.to_nat (GK ka 0)) by lia.
  rewrite oldM_memR. replace (i0K ka) with (S (i0K ka - 1)) at 2 by lia.
  cbn [seq]. cbn [rev]. rewrite map_app, memR_app. cbn [map memR]. rewrite HR0, WOv_mem, zeros_add. reflexivity.
Qed.
Lemma i0_ge : (2 <= i0K ka)%nat.
Proof. unfold i0K. lia. Qed.
Theorem death_odd : Nat.odd m0 = true ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN (LOd m0 l Fb0) (map (chk ka) (seq 0 k))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intro Ho. pose proof HR as (_ & HN & HL & _).
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _ & IK).
  assert (HP : (1 <= P0)%nat) by (unfold P0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN (LOd m0 l Fb0) (map (chk ka) (seq 0 k))) 2 G R Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|].
  eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact (odd_res_real m0 l Hm Ho HR jw j0 Fb0 R0 HW HF HG)|].
  rewrite (lin3e77_rold.RoldO_struct m0 l Hm HR jw j0 Fb0 R0 HW HG Ho), (Rold_memR ltac:(pose proof i0_ge; lia)).
  eapply evstep_trans; [exact (old_loop ka ltac:(lia) HO _ _)|].
  rewrite (chunks_join ka _ _ ltac:(lia)).
  replace (i0K ka + S (k - i0K ka - 1)) with k by lia. apply evstep_refl.
Qed.
Theorem death_even : (2 <= m0)%nat -> Nat.even m0 = true -> forall Fbs,
  Fbs = FbQ p c K ka gA gB 0 Fb0 k ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN (LE l Fbs) (map (chk ka) (seq 0 (S k)))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intros H2 He Fbs EF. pose proof HR as (_ & HN & HL & _).
  destruct (fits_even m0 l H2 He HN HL) as (FT & _ & IK & _).
  assert (HP : (1 <= P0)%nat) by (unfold P0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN (LE l Fbs) (map (chk ka) (seq 0 (S k)))) 2 G R Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|].
  eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact (even_res_real m0 l H2 He HR jw j0 Fb0 R0 HW HF HG)|].
  rewrite (lin3e77_rold.RoldE_struct m0 l Hm HR jw j0 Fb0 R0 HW HG H2 He), (Rold_memR ltac:(pose proof i0_ge; lia)).
  eapply evstep_trans; [exact (old_loop ka ltac:(lia) HO _ _)|].
  rewrite (chunks_join ka _ _ ltac:(lia)). rewrite <- EF.
  replace (i0K ka + S (k - i0K ka)) with (S k) by lia. apply evstep_refl.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e78_real.

Module lin3e78_seq.
Import lin3r_rules lin3r_round lin3k_phi lin3d18_frame lin3d25_comp lin3d26_debris lin3d27_death lin3e22_chk lin3e23_seq lin3e25_body lin3e65_const
 lin3e65_lock lin3e69_seq lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e72_join lin3e74_cyc lin3e74_c0 lin3e74_run lin3e74_seq lin3e76_stop
 lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain lin3e16_res lin3e23_end lin3e71_step lin3e75_all lin3e78_old lin3e78_word lin3e78_real.
Lemma gap0_real m0 l : (1 <= m0)%nat -> RealL m0 l -> lNA l <= WB (lp l) - 2 ->
  gapZ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l)
       (Z.to_N (lin3e23_end.Fb1Z (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l))) 0 = 4 + Z.of_N (GK (m0 + 2) 0).
Proof.
  intros Hm HR HNA. pose proof HR as (_ & HN & HL & _).
  destruct (good0_1 m0 l Hm HR HNA) as [G1 _].
  pose proof (Fb1_val m0 l Hm HR HNA) as EF. destruct (EV0_bd m0 l Hm HR HNA) as [_ ED].
  pose proof (GK_val m0 l Hm HN HL 0) as EG. change (16 ^ Z.of_nat 0) with 1 in EG.
  pose proof (P4_L m0 l Hm HN HL) as PL. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold gapZ. cbn [FbQ]. rewrite (gK_val m0 l Hm HN HL), Z2N.id by lia. rewrite EF.
  replace ((1440 * aL m0 + 828) * 1) with (828 + 1440 * aL m0) in EG by ring.
  set (w := 4 ^ Z.of_nat (lp l) * (828 + 1440 * aL m0)) in *.
  set (e0 := EvEK (lp l) (lin3e23_end.x0N (m0 + 2))) in *. set (e1 := EvEK (lp l) (xqN (m0 + 2) 0)) in *.
  set (g := Z.of_N (GK (m0 + 2) 0)) in *. set (pp := 4 ^ Z.of_nat (lp l)) in *. clearbody w e0 e1 g pp. lia.
Qed.
Section Seq.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation k := (kOf (seqL n)).
Local Notation KAc := (map N.to_nat (lTkA (seqL n))).
Local Notation ka := (S n + 2)%nat.
Local Notation P0 := (P0K (S n + 2)).
Local Notation Fb1 := (Z.to_N (lin3e23_end.Fb1Z (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)))).
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))).
Local Notation FbsS := (FbQ (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)) 0 Fb1 (kOf (seqL n))).
Local Notation gfar Fb0 := (gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0).
Theorem start_death_odd Fb0 R : Nat.even n = true -> Fin R -> Good0 (S n) l Fb0 ->
  lin3d27_death.Kd P0 + lin3d25_comp.Uout P0 + 4 <= gfar Fb0 ->
  exists g', Z.of_nat g' = gfar Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  lin3e23_end.Start p KAc G0 Fb0 R -[tm]->+
  lin3w_wipe.CHr (resN (LOd (S n) l Fb1) (map (chk ka) (seq 0 k))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intros He HF HG Hroom. pose proof (OldOK_all ka ltac:(lia)) as HO. assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact He).
  pose proof (wins_all n) as HW.
  pose proof (lin3d27_death.Kd_nonneg P0) as K0.
  assert (U0 : 0 <= lin3d25_comp.Uout P0) by (apply lin3d18_frame.UO_nonneg; [right; reflexivity | pose proof (Lp_pos P0); lia]).
  assert (E4 : Z.to_nat (gfar Fb0) = (4 + (Z.to_nat (gfar Fb0) - 4))%nat) by lia.
  assert (HR0 : lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gfar Fb0)) *> R = lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(4 + (Z.to_nat (gfar Fb0) - 4)) *> R)
    by (rewrite <- E4; reflexivity).
  assert (Hroom' : lin3d27_death.Kd P0 <= Z.of_nat (Z.to_nat (gfar Fb0) - 4) - lin3d25_comp.Uout P0) by lia.
  destruct (death_odd (S n) l ltac:(lia) (memo_seq_closed n) (jwN n) _ Fb1 _ R (Z.to_nat (gfar Fb0) - 4)
              (winsN_eq n _ HW) (Fin_R1 (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) Fb0 R HF)
              (good0_1 (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n)) HO
              (gap0_real (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n))
              HR0 Hroom' Ho) as (g' & Eg & Hrun).
  exists g'. split; [lia|].
  eapply progress_trans; [exact (start_SA (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (jwN n) _ Fb0 R (winsN_eq n _ HW) (gsb_seq n) HF HG)|].
  exact Hrun.
Qed.
Theorem start_death_even Fb0 R : Nat.odd n = true -> Fin R -> Good0 (S n) l Fb0 ->
  lin3d27_death.Kd P0 + lin3d25_comp.Uout P0 + 4 <= gfar Fb0 ->
  exists g', Z.of_nat g' = gfar Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  lin3e23_end.Start p KAc G0 Fb0 R -[tm]->+
  lin3w_wipe.CHr (resN (LE l FbsS) (map (chk ka) (seq 0 (S k)))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intros Ho HF HG Hroom. pose proof (OldOK_all ka ltac:(lia)) as HO. destruct (n_ev n Ho) as [N2 Ne].
  pose proof (wins_all n) as HW.
  pose proof (lin3d27_death.Kd_nonneg P0) as K0.
  assert (U0 : 0 <= lin3d25_comp.Uout P0) by (apply lin3d18_frame.UO_nonneg; [right; reflexivity | pose proof (Lp_pos P0); lia]).
  assert (E4 : Z.to_nat (gfar Fb0) = (4 + (Z.to_nat (gfar Fb0) - 4))%nat) by lia.
  assert (HR0 : lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gfar Fb0)) *> R = lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(4 + (Z.to_nat (gfar Fb0) - 4)) *> R)
    by (rewrite <- E4; reflexivity).
  assert (Hroom' : lin3d27_death.Kd P0 <= Z.of_nat (Z.to_nat (gfar Fb0) - 4) - lin3d25_comp.Uout P0) by lia.
  destruct (death_even (S n) l ltac:(lia) (memo_seq_closed n) (jwN n) _ Fb1 _ R (Z.to_nat (gfar Fb0) - 4)
              (winsN_eq n _ HW) (Fin_R1 (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) Fb0 R HF)
              (good0_1 (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n)) HO
              (gap0_real (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n))
              HR0 Hroom' N2 Ne _ eq_refl) as (g' & Eg & Hrun).
  exists g'. split; [lia|].
  eapply progress_trans; [exact (start_SA (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (jwN n) _ Fb0 R (winsN_eq n _ HW) (gsb_seq n) HF HG)|].
  exact Hrun.
Qed.
End Seq.
End lin3e78_seq.
