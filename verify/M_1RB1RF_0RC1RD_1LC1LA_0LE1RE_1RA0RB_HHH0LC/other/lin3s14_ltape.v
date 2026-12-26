From BusyCoq Require BB62 Helper.
From L3 Require lin3d38_level0 lin3s7_blk lin3s9_fresh lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s2_level0 lin3s3_ret lin3s3_walk lin3s11_tape.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition tok (q : nat) : N := N.shiftl 1 (N.of_nat (2 * q + 3)).
Lemma tok_eq q : tok q = (6 * LpN q + 2)%N.
Proof. unfold tok. apply lin3s9_fresh.shiftl_LpN. Qed.
Fixpoint toksN (a m : nat) : list N :=
  match m with O => [] | S m' => 2%N :: tok a :: toksN (S a) m' end.
Lemma toksN_add m1 : forall a m2, toksN a (m1 + m2) = toksN a m1 ++ toksN (a + m1) m2.
Proof.
  induction m1 as [|m1 IH]; intros a m2; cbn [toksN Nat.add app]; [rewrite Nat.add_0_r; reflexivity|].
  rewrite IH. replace (S a + m1)%nat with (a + S m1)%nat by lia. reflexivity.
Qed.
Lemma toksN_ge2 a m : Forall (le 2) (map N.to_nat (toksN a m)).
Proof.
  revert a. induction m as [|m IH]; intro a; cbn [toksN map]; [constructor|].
  constructor; [cbn; lia|]. constructor; [|apply IH].
  rewrite tok_eq. pose proof (lin3s7_blk.LpN_pos a). lia.
Qed.
Lemma stackN_app T1 T2 : stackN (T1 ++ T2) = stackN T1 ++ stackN T2.
Proof. induction T1 as [|t T1 IH]; [reflexivity|]. cbn [app stackN]. rewrite IH. reflexivity. Qed.
Inductive litem : Type :=
  | LRuns (l : list run)
  | LTok (a m : nat).
Fixpoint matL (ZL : list litem) : list run :=
  match ZL with
  | [] => []
  | LRuns l :: ZL' => l ++ matL ZL'
  | LTok a m :: ZL' => stackN (toksN a m) ++ matL ZL'
  end.
Definition appL (c : rcfg) (X : list run) : rcfg := let '(q, LL, s, RR) := c in (q, LL ++ X, s, RR).
Definition lscfg : Type := (scfg * list litem)%type.
Definition sdenL (c : lscfg) : Q * tape := let '((c0, Z), ZL) := c in sden (appL c0 (matL ZL), Z).
Theorem sdenL_eq q LL s RR Z ZL :
  sdenL (((q, LL, s, RR), Z), ZL) = (q, (den LL (den (matL ZL) 0inf), s, den RR (den (matI Z) 0inf))).
Proof. cbn [sdenL appL]. rewrite sden_eq, den_app. reflexivity. Qed.
Theorem sdenL_nil c Z : sdenL ((c, Z), []) = sden (c, Z).
Proof. destruct c as [[[q LL] s] RR]. cbn [sdenL appL matL]. rewrite app_nil_r. reflexivity. Qed.
Lemma appL_app c X Y : appL (appL c X) Y = appL c (X ++ Y).
Proof. destruct c as [[[q LL] s] RR]. cbn [appL]. rewrite app_assoc. reflexivity. Qed.
Lemma appL_nil c : appL c [] = c.
Proof. destruct c as [[[q LL] s] RR]. cbn [appL]. rewrite app_nil_r. reflexivity. Qed.
Lemma retV_app T1 : forall T2 V, retV (T1 ++ T2) V = retV T2 (retV T1 V).
Proof. induction T1 as [|t T1 IH]; intros T2 V; [reflexivity|]. cbn [app retV]. apply IH. Qed.
Theorem retV_den_gen Tk : forall V z, den (retV Tk V) z = den (retV Tk []) (den V z).
Proof.
  induction Tk as [|t Tk IH]; intros V z; [reflexivity|]. cbn [retV].
  rewrite IH, (IH (pushm S0 (t - 2) (pushm S1 3 []))). f_equal.
  rewrite !pushm_den. reflexivity.
Qed.
Lemma trainS_snoc M : forall p w, trainS p (S M) w = trainS p M ([S0]^^(N.to_nat (6 * LpN (p - M))) *> [S1]^^6 *> w).
Proof.
  induction M as [|M IH]; intros p w.
  - cbn [trainS]. rewrite Nat.sub_0_r. reflexivity.
  - change (trainS p (S (S M)) w) with ([S0]^^(N.to_nat (6 * LpN p)) *> [S1]^^6 *> trainS (Nat.pred p) (S M) w).
    rewrite IH. replace (Nat.pred p - M)%nat with (p - S M)%nat by lia. reflexivity.
Qed.
Theorem retV_toks m : forall a w, den (retV (toksN a m) []) w = trainS (a + m - 1) m w.
Proof.
  induction m as [|m IH]; intros a w; [reflexivity|].
  change (toksN a (S m)) with ([2%N; tok a] ++ toksN (S a) m).
  rewrite retV_app, retV_den_gen, IH.
  replace (a + S m - 1)%nat with (S a + m - 1 + 0)%nat by lia. rewrite Nat.add_0_r.
  rewrite trainS_snoc. replace (S a + m - 1 - m)%nat with a by lia. f_equal.
  cbn [retV]. rewrite !pushm_den. cbn [den]. rewrite tok_eq.
  replace (6 * LpN a + 2 - 2)%N with (6 * LpN a)%N by lia.
  change (N.to_nat (2 - 2)) with O. cbn [lpow Str_app].
  rewrite app_lpow_add. reflexivity.
Qed.
Theorem walk_gen Tk Lr a Rr : Tk <> [] -> Forall (le 2) (map N.to_nat Tk) -> (2 <= a)%N ->
  LB (denote (C, stackN Tk ++ Lr, S1, (S0, a) :: Rr)) (denote (C, Lr, S1, pushm S0 2 (retV Tk (pushm S0 (a - 2) Rr)))) 0.
Proof.
  intros HT HF Ha.
  set (r := den (pushm S0 (a - 2) Rr) 0inf).
  pose proof (lin3w_wipe.walk2_sound (map N.to_nat Tk) [Tp] (den Lr 0inf) r eq_refl) as H.
  rewrite walk2_all in H by exact HF. cbn [fst snd] in H.
  apply multistep_evstep_iff in H. destruct H as [t Ht].
  assert (E1 : denote (C, stackN Tk ++ Lr, S1, (S0, a) :: Rr) =
               lin3w_wipe.CHr (den Lr 0inf) (map N.to_nat Tk) [Tp] r).
  { rewrite denote_eq, stackN_den. unfold lin3w_wipe.CHr.
    unfold r. rewrite pushm_den. cbn [den rs rc].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2)) by lia. rewrite <- app_lpow_add. reflexivity. }
  rewrite E1. exists t. split; [lia|].
  unfold lin3w_wipe.CHr in Ht. cbn [ls] in Ht.
  rewrite denote_eq. rewrite pushm_den.
  rewrite (lin3w_wipe.rs_tl0r _ r (lin3d38_level0.startsPO'_fw (map N.to_nat Tk) [Tp] eq_refl)) in Ht.
  rewrite (retV_den Tk [Tp] (pushm S0 (a - 2) Rr) r HF eq_refl) in Ht by (cbn [tl0 rs]; reflexivity).
  unfold lin3w_wipe.CHr. exact Ht.
Qed.
