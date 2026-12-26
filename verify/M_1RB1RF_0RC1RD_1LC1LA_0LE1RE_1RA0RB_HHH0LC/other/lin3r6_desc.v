From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_fdesc lin3c1_entry.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Definition gtok (p : nat) : nat := 6 * Lp p + 2.
Definition dtrain (q : nat) : list nat := flat_map (fun p => [2; gtok p]) (seq 2 (q - 2)).
Lemma tok_pow p : gtok p = 2 ^ (2 * p + 3).
Proof.
  unfold gtok. induction p as [|p IH]; [reflexivity|].
  cbn [Lp]. replace (2 * S p + 3) with (S (S (2 * p + 3))) by lia. rewrite !Nat.pow_succ_r'. lia.
Qed.
Lemma dtrain_S q : 2 <= q -> dtrain (S q) = dtrain q ++ [2; gtok q].
Proof.
  intro Hq. unfold dtrain. replace (S q - 2) with (S (q - 2)) by lia. rewrite seq_S, flat_map_app.
  cbn [flat_map app]. replace (2 + (q - 2)) with q by lia. reflexivity.
Qed.
Lemma ls_app_r l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; cbn [ls app]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma fstep_free q T s n l0 : T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  cfgR l0 n (enc (phiO q s)) (tc T *> 0inf) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * s + n]) 2 (enc (phiO (q - 1) (2 * Lp (q - 1) - 2))) (tc T *> 0inf).
Proof.
  intros HT Hq Hs.
  assert (Hp : 1 <= q - 1) by lia. pose proof (Lp_pos (q - 1)) as Hl.
  destruct (conjO (q - 1) (2 * Lp (q - 1) - 1) T HT ltac:(lia)) as [c Hc].
  replace (2 * Lp (q - 1) - 1 - 1) with (2 * Lp (q - 1) - 2) in Hc by lia.
  set (b := usedF (FO q T) s s + usedEnd (FO q T) + c).
  destruct (fstep q T s n b l0 0inf _ _ c HT Hq Hs Hc (le_n b)) as (_ & _ & H).
  rewrite zeros_inf in H. fold b in H. rewrite Nat.sub_diag in H. cbn [lpow Str_app] in H.
  exact H.
Qed.
Theorem fdesc_free q : forall T s n l0, T = tE \/ T = t1 -> 2 <= q -> s <= 2 * Lp q ->
  cfgR l0 n (enc (phiO q s)) (tc T *> 0inf) -[tm]->*
  cfgR (ls l0 (dtrain q ++ [2; 6 + 3 * s + n])) 2 (enc (phiO 1 (2 * Lp 1 - 2))) (tc T *> 0inf).
Proof.
  induction q as [|q IH]; intros T s n l0 HT Hq Hs; [lia|].
  destruct (Nat.eq_dec q 1) as [->|Hq1].
  - exact (fstep_free 2 T s n l0 HT Hq Hs).
  - assert (Hq2 : 2 <= q) by lia.
    eapply evstep_trans; [apply (fstep_free (S q) T s n l0 HT Hq Hs)|].
    replace (S q - 1) with q by lia.
    eapply evstep_trans; [apply (IH T (2 * Lp q - 2) 2 (ls l0 [2; 6 + 3 * s + n]) HT Hq2 ltac:(lia))|].
    replace (6 + 3 * (2 * Lp q - 2) + 2) with (gtok q) by (unfold gtok; pose proof (Lp_ge5 q ltac:(lia)); lia).
    rewrite dtrain_S by exact Hq2. rewrite !ls_app_r. apply evstep_refl.
Qed.
