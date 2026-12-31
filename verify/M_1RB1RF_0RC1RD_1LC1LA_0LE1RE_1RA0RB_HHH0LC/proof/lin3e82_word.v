From L3 Require Import e0_to_e0_fastphi e17_to_e54_endl e9_to_e16_pi r_to_t_count.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_word lin3c1_entry.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e17_any.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regV (Hd : list nat) (X : list ps) : list rt := enc (vbody Hd X).
Definition hok (Hd : list nat) : bool := match Hd with [] => true | [h] => h <=? 1 | _ => false end.
Definition hv (Hd : list nat) : Z := match Hd with [h] => Z.of_nat h | _ => 0%Z end.
Definition Eh (Hd : list nat) (X : list ps) : Z := (Ew X - hv Hd * 4 ^ Z.of_nat (S (length X)))%Z.
Lemma hok_le Hd : hok Hd = true -> Forall (fun d => d <= 1) Hd.
Proof.
  destruct Hd as [|h [|h2 Hd]]; cbn [hok]; intro H; try discriminate; [constructor|].
  apply Nat.leb_le in H. constructor; [exact H|constructor].
Qed.
Lemma rl_dg w : rl (enc (dg w)) = 6 * length w + N.to_nat (cellsW w).
Proof.
  induction w as [|x v IH]; [reflexivity|]. cbn [dg]. rewrite enc_app, rl_app, IH. cbn [cellsW length].
  destruct x; cbn [pdig enc dt repeat app rl rtl ccl]; lia.
Qed.
Definition hc (Hd : list nat) : nat := match Hd with [h] => 3 + h | _ => 0 end.
Lemma hok_cases Hd : hok Hd = true -> Hd = [] \/ Hd = [0] \/ Hd = [1].
Proof.
  destruct Hd as [|h [|h2 Hd]]; cbn [hok]; intro H; try discriminate; [tauto|].
  apply Nat.leb_le in H. destruct h as [|[|h]]; [tauto|tauto|lia].
Qed.
Lemma rl_regP Hd X : hok Hd = true -> rl (regP Hd X) = 6 * length X + N.to_nat (cellsW X) + 8 + hc Hd.
Proof.
  intros HH. unfold regP. rewrite !enc_app, !rl_app, rl_dg.
  destruct (hok_cases Hd HH) as [->|[->| ->]]; cbn [enc dt repeat app rl rtl hc]; lia.
Qed.
Lemma snoc_ex (X : list ps) : X <> [] -> exists w x, X = w ++ [x].
Proof. intro H. destruct (exists_last H) as (w & x & E). exists w, x. exact E. Qed.
Lemma rl_regV_all Hd X : X <> [] ->
  rl (regV Hd X) + tlen (vtail X) = 6 * length X + N.to_nat (cellsW X) + 4 + rl (enc Hd).
Proof.
  intro HX. pose proof (lin3r20_round.vbody_cells Hd X HX) as E. rewrite rl_enc. unfold regV. lia.
Qed.
Lemma rl_regV Hd X : hok Hd = true -> X <> [] ->
  rl (regV Hd X) + tlen (vtail X) = 6 * length X + N.to_nat (cellsW X) + 4 + hc Hd.
Proof.
  intros HH HX. rewrite (rl_regV_all Hd X HX).
  destruct (hok_cases Hd HH) as [->|[->| ->]]; reflexivity.
Qed.
Definition tin (v : bool) (T : tailT) (X : list ps) : tailT := if v then vtail X else T.
Definition rin (v : bool) (Hd : list nat) (X : list ps) : list rt := if v then regV Hd X else regP Hd X.
Definition inOK (v : bool) (T : tailT) (X : list ps) : Prop := if v then X <> [] else T = tE \/ T = t1.
(* An index of the odd encoding is a register: a head digit h and the word blk P rho, whose value is linear in rho. *)
Lemma code_reg P h rho : h <= 1 -> rho < Lp P -> enc (phiO P (sof P h rho)) = regP [h] (blk P rho).
Proof. intros Hh Hr. unfold regP. rewrite phiO_hw, odd_codes by assumption. reflexivity. Qed.
Lemma ew_blk P rho : rho < Lp P -> okG (blk P rho) /\ (Ew (blk P rho) + Z.of_N (cellsW (blk P rho)) + 2 * Z.of_nat P = 3 * Z.of_nat rho)%Z.
Proof.
  intro H. assert (R : (N.of_nat rho < LpN P)%N) by (rewrite LpN_eq; lia). pose proof (blk_okG P _ R) as K. rewrite blkN_eq in K. split; [exact K|].
  pose proof (lin3e15_psi.idx3 _ (lin3e17_word.okG_fex _ K)) as J. rewrite blk_len, <- blkN_eq, (idx_blkN P _ R) in J. rewrite <- blkN_eq. lia.
Qed.
(* The registers at the top of the range, by the distance from its end. *)
Lemma top_blk c P : blkN P (LpN P - N.of_nat c) = blk P (Lp P - c).
Proof. rewrite LpN_eq, <- blkN_eq. f_equal. lia. Qed.
Lemma top_code c P : c < Lp P -> enc (phiO P (2 * Lp P - c)) = regP [0] (blk P (Lp P - S c)).
Proof. intro C. rewrite <- code_reg by lia. do 2 f_equal. unfold sof. cbn [Nat.eqb]. lia. Qed.
(* A fresh register of size P: the head digit 0 and the word wFresh P. A blocked fall ends in one, and a dropped marker leaves one. *)
Definition wFresh (P : nat) : list ps := blkN P (LpN P - 3).
Lemma fresh_word P : 1 <= P -> let w := wFresh P in
  enc (phiO P (2 * Lp P - 2)) = regP [0] w /\ okG w /\ w <> [] /\ length w = P /\ idx w = (LpN P - 3)%N /\
  (Ew w + Z.of_N (cellsW w) = 4 ^ Z.of_nat (S P) - 2 * Z.of_nat P - 10)%Z.
Proof.
  intros HP w. pose proof (lin3c1_entry.Lp_ge5 P HP) as L5. assert (W : w = blk P (Lp P - 3)) by exact (top_blk 3 P).
  destruct (ew_blk P (Lp P - 3) ltac:(lia)) as (K & V). pose proof (f_equal Z.of_N (lin3z04_blk.pow_L P)) as F. rewrite LpN_eq in F. rewrite <- W in K, V.
  assert (L : length w = P) by (rewrite W; apply blk_len).
  split; [rewrite W; apply (top_code 2); lia|split; [exact K|split; [intro E; rewrite E in L; cbn in L; lia|split; [exact L|split; [|lia]]]]].
  apply idx_blkN. rewrite LpN_eq. lia.
Qed.
