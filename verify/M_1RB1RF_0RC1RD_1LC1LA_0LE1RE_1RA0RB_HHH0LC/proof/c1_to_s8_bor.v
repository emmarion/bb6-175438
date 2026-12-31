(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 r2_to_r6_sym r_to_t_count.
From L3 Require lin3z09_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s7_child.
Import lin3s7_blk List ListNotations.
Local Open Scope N_scope.
(* One low part serves all widths.  The last two bits are zero and
   the next j pairs of bits spell out the last j base-four digits.
   Space above those digits protects the unread prefix. *)
Definition lowPart (j : nat) (T : N) := N.land T (N.ones (2 * N.of_nat (S j))).
Definition fits (j : nat) (T D : N) :=
  let u := lowPart j T in
  (u + D + 7 <=? 4 ^ N.of_nat (S j)) && okb (lin3z09_word.lowDigits u j).
Lemma lowPart_mod j T : lowPart j T = T mod 4 ^ N.of_nat (S j).
Proof. unfold lowPart. rewrite N.land_ones, N.pow_mul_r. reflexivity. Qed.
Lemma lowPart_Tv u v : lowPart (length v) (Tv (u ++ v)) = Tv v.
Proof.
  rewrite lowPart_mod, Tv_app. destruct (Tv_div4 u) as [k ->].
  replace (4 ^ N.of_nat (length v) * (4 * k)) with (k * 4 ^ N.of_nat (S (length v)))
    by (rewrite pow4_S; ring).
  rewrite N.add_comm, N.Div0.mod_add. apply N.mod_small. pose proof (Tv_bnd v). lia.
Qed.
Lemma fits_ok j W : NF W -> fits j (Tv W) (sD W) = true -> okW W.
Proof.
  intro Hn. unfold fits. cbv zeta. rewrite lin3z09_word.lowDigits_eq.
  destruct (Nat.le_gt_cases j (length W)) as [H|H].
  - set (u := firstn (length W - j) W). set (v := skipn (length W - j) W).
    assert (E : W = u ++ v) by (symmetry; apply firstn_skipn).
    assert (V : length v = j) by (unfold v; rewrite skipn_length; lia).
    rewrite E in Hn |- *. apply NF_app in Hn as [Hu Hv].
    rewrite <- V, lowPart_Tv.
    assert (A : lowW (Tv v) (length v) = v) by exact (lowW_eq _ [] _ Hv eq_refl).
    rewrite A. intro F. apply andb_prop in F as [B F].
    apply okW_crit2; [exact Hu|apply okb_ok, F|apply N.leb_le, B].
  - assert (B : lowPart j (Tv W) = Tv W).
    { rewrite lowPart_mod. apply N.mod_small.
      apply (N.lt_le_trans _ (4 ^ N.of_nat (S (length W)))); [|apply N.pow_le_mono_r; lia].
      pose proof (Tv_bnd W). lia. }
    rewrite B. intro F. apply andb_prop in F as [_ F].
    replace j with ((j - length W) + length W)%nat in F by lia.
    rewrite lowW_zeros in F by (intros; apply Tv_digit_high; lia).
    assert (A : lowW (Tv W) (length W) = W) by exact (lowW_eq _ [] _ Hn eq_refl).
    rewrite A in F. apply okb_ok in F.
    induction (j - length W)%nat as [|n IH]; [exact F|apply IH; exact (proj1 F)].
Qed.
Local Close Scope N_scope.
End lin3s7_child.

Module lin3s9_fresh.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk.
Local Open Scope N_scope.
Lemma cellsW_le w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Theorem round_fresh q T : (T = tE \/ T = t1) -> (1 <= q)%nat ->
  exists Y T', roundT (enc (lin3e1b_fastphi2.phiONW2 q (2 * lin3b1_jump.LpN q - 1))) T =
               Some (Y, T', if snd (rnd (blkN q (LpN q - 2))) then 4%nat else 0%nat).
Proof.
  intros HT Hq. destruct q as [|p]; [lia|].
  assert (H5 : 5 <= LpN (S p)) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  rewrite lin3e1b_fastphi2.phiONW2_N. unfold phiON, phiVO_hwN, oddhw.
  destruct (N.eqb_spec (2 * LpN (S p) - 1) 0) as [E|_]; [lia|].
  destruct (N.leb_spec (2 * LpN (S p) - 1) (LpN (S p))) as [E|_]; [lia|].
  replace (2 * LpN (S p) - 1 - LpN (S p) - 1) with (LpN (S p) - 2) by lia.
  cbn [fst snd app].
  pose proof (bridge [0%nat] (blkN (S p) (LpN (S p) - 2)) T ltac:(repeat constructor) HT) as B.
  cbn [app] in B. rewrite B.
  destruct (rnd (blkN (S p) (LpN (S p) - 2))) as [[w' c] e]. cbn [snd]. eauto.
Qed.
End lin3s9_fresh.

Module lin3s8_bor.
Local Open Scope N_scope.
(* Twelve digits suffice for the accelerated jumps used here. A failed
   window check leaves the evaluator free to take the next alternative. *)
Definition windowSize : nat := 12.
Local Close Scope N_scope.
End lin3s8_bor.
