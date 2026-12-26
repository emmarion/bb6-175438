From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e56_memo lin3e63_step lin3e65_child lin3e69_easy lin3e69_size lin3d16_seeds lin3e70_child lin3e70_chk lin3e70_step lin3e70_two.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem N15E_div p c k gA gB : exists w, N15E p c k gA gB = 15 * w.
Proof.
  unfold N15E, UcR. replace (2 * p + 4)%nat with (2 * (p + 2))%nat by lia. rewrite FF_16.
  destruct (pow16_15 (p + 2 + 1)) as [q [_ E]]. rewrite E.
  set (Y := YzL p c k gA gB - 8 * Z.of_nat p - 30). set (A := cntE (S (S p)) p (G2E p c k gA gB)).
  set (B := Z.of_N (FbT p c k gA gB (hbE p c k gA gB)) - 4). set (P := Z.of_nat (2 * (p + 2))).
  exists (22 * (15 * q * q + 2 * q) - 8 * (P + 3) * (15 * q + 1 + 1) - 2 * (15 * q + 1) * Y + A + B + 10 * q + 20 * Z.of_nat p + 73).
  clearbody Y A B P. ring.
Qed.
Lemma LN_allE l : (15 * (tAzE l - 6) =? N15E (lp l) (lc l) (kOf l) (lgA l) (lgB l)) = true.
Proof.
  unfold tAzE. destruct (N15E_div (lp l) (lc l) (kOf l) (lgA l) (lgB l)) as [w E]. apply Z.eqb_eq. rewrite E.
  replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia. ring.
Qed.
Definition runE (m : nat) (w : EWit) (l : Lv) : bool :=
  evC (lp l) (lc l) (kOf l) (lgA l) (lgB l) (lNA l) 0 &&
  evT (lp l) (lc l) (kOf l) (lgA l) (lgB l) w (Z.to_N (tpzE m l)) && evT (lp l) (lc l) (kOf l) (lgA l) (lgB l) w (Z.to_N (tAzE l)) &&
  chC (lp l) (lc l) (kOf l) (lgA l) (lgB l) w &&
  roomE (lp l) (lc l) (kOf l) (lgA l) (lgB l) (Z.to_N (tpzE m l)) && roomE (lp l) (lc l) (kOf l) (lgA l) (lgB l) (Z.to_N (tAzE l)).
Lemma evenC_run m0 w l : S (lp l) = pk (S m0) -> runE (S m0) w l = true -> evenC (S m0) w l = true.
Proof.
  intros E H. unfold runE in H. do 5 (apply andb_prop in H as [H ?]).
  unfold evenC.
  rewrite (lvG m0 (lp l) E), (lvU m0 (lp l) E), (LN_allE l), H.
  rewrite (lvK m0 (lp l) E).
  rewrite (proj2 (Nat.eqb_eq _ _) (Qn_pk m0 (lp l) E)).
  repeat match goal with Hx : _ = true |- _ => rewrite Hx; clear Hx end. reflexivity.
Qed.
Theorem stepE_realR m0 w l : Real m0 l -> runE (S m0) w l = true -> LCIE l = true -> Real (S m0) (nextE (S m0) l).
Proof.
  intros HR HB HI. destruct HR as (HS & HN & HL & HNA).
  exact (stepE_R m0 w l (conj HS (conj HN (conj HL HNA))) (evenC_run m0 w l (proj1 HL) HB) HI).
Qed.
