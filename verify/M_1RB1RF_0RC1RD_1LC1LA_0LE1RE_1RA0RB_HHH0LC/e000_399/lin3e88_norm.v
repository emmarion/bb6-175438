From L3 Require lin3c1_entry.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3e15_psi lin3e15_cross lin3e17_any lin3e48_abse.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition rw (w : list ps) : list ps := fst (fst (rnd w)).
Fixpoint itw (n : nat) (w : list ps) : list ps := match n with O => w | S k => itw k (rw w) end.
Lemma okGS_complete w : okG w -> exists l sl, okGS w = Some (l, sl).
Proof.
  induction w as [|x v IH]; intro H; [exists 1%N, 0%N; reflexivity|].
  cbn [okG] in H. destruct H as [Hv Hx]. destruct (IH Hv) as (l0 & s0 & E).
  destruct (okGS_ok v l0 s0 E) as (_ & _ & El & Es). cbn [okGS]. rewrite E. unfold okG1.
  destruct x.
  - destruct (N.leb_spec 1 s0); [eauto|lia].
  - eauto.
  - destruct (N.eqb_spec s0 0); [eauto|lia].
  - eauto.
  - eauto.
  - destruct (N.eqb_spec s0 0); [eauto|lia].
Qed.
Lemma okI_complete w : okG w -> (1 <= idx w)%N -> okI w = true.
Proof.
  intros H H1. destruct (okGS_complete w H) as (l & sl & E). unfold okI. rewrite E.
  destruct (okGS_ok w l sl E) as (_ & _ & _ & Es). apply N.leb_le. lia.
Qed.
Lemma rnd_okG v : okG v -> exists e,
  rnd v = (blkN (length v) (if (idx v =? 0)%N then LpN (length v) - 1 else idx v - 1)%N, (idx v =? 0)%N, e).
Proof.
  intro Hv. destruct (okG_blk v Hv) as (Hf & Hlt & Hb).
  set (p := length v) in *. set (rho := N.to_nat (idx v)).
  assert (Hr : rho < Lp p) by (unfold rho; rewrite LpN_eq in Hlt; lia).
  destruct (rnd_blk p rho Hr) as [e E]. exists e.
  rewrite <- (N2Nat.id (idx v)) in Hb. fold rho in Hb. rewrite blkN_eq in Hb. rewrite Hb in E. rewrite E.
  unfold predw. pose proof (Lp_pos p) as HL.
  destruct (Nat.eqb_spec rho 0) as [E0|E0]; destruct (N.eqb_spec (idx v) 0) as [E1|E1]; try (unfold rho in *; lia).
  - rewrite <- blkN_eq. repeat f_equal. rewrite LpN_eq. lia.
  - rewrite <- blkN_eq. repeat f_equal. unfold rho. lia.
Qed.
Theorem okG_rnd1 x v : okG v -> okG (rw (x :: v)).
Proof.
  intro Hv. unfold rw. destruct (ps_eq_dec x pBp) as [->|Hx].
  { cbn. split; [exact Hv|exact I]. }
  rewrite (rnd_cons x v Hx). cbn [fst]. destruct (rnd_okG v Hv) as [e E]. rewrite E. cbn [fst snd].
  destruct (okG_blk v Hv) as (Hf & Hlt & Hb). pose proof (LpN_pos (length v)) as HL.
  set (r' := (if (idx v =? 0)%N then (LpN (length v) - 1)%N else (idx v - 1)%N)).
  assert (Hr' : (r' < LpN (length v))%N) by (unfold r'; destruct (N.eqb_spec (idx v) 0); lia).
  cbn [okG]. split; [apply blk_okG; exact Hr'|]. rewrite blkN_length, (idx_blkN _ _ Hr').
  unfold r'. destruct (N.eqb_spec (idx v) 0); destruct x; cbn [pre pinc]; try congruence; try exact I; lia.
Qed.
Lemma rw_length w : length (rw w) = length w.
Proof. unfold rw, rnd. apply lin3c1_entry.rndc_len. Qed.
Lemma itw_length n : forall w, length (itw n w) = length w.
Proof. induction n as [|n IH]; intro w; [reflexivity|]. cbn [itw]. rewrite IH. apply rw_length. Qed.
Theorem okG_rw w : okG w -> okG (rw w).
Proof. destruct w as [|x v]; [intros _; exact I|]. cbn [okG]. intros [Hv _]. apply okG_rnd1. exact Hv. Qed.
Lemma okG_itw n : forall w, okG w -> okG (itw n w).
Proof. induction n as [|n IH]; intros w H; [exact H|]. cbn [itw]. apply IH, okG_rw, H. Qed.
Lemma rndc_app u t cin : ~ In pBp u ->
  rndc cin (u ++ t) = let '(t', c, e) := rndc cin t in let '(u1, c1, _) := rndc c u in (u1 ++ t', c1, e).
Proof.
  induction u as [|x u IH]; intro Hb.
  - cbn [app rndc]. destruct (rndc cin t) as [[t' c] e]. reflexivity.
  - assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    assert (Hb' : ~ In pBp u) by (intro; apply Hb; right; assumption).
    cbn [app]. destruct x; try congruence; cbn [rndc]; rewrite (IH Hb');
      destruct (rndc cin t) as [[t' c] e]; destruct (rndc c u) as [[u1 c1] e1]; reflexivity.
Qed.
Lemma nfrz_len w : (N.to_nat (nfrz w) <= length w)%nat.
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [nfrz length]. destruct (nfz x); lia. Qed.
Lemma nfrz_rw w : (nfrz (rw w) <= nfrz w + 1)%N.
Proof.
  unfold rw. destruct (rnd w) as [[w' c] e] eqn:E. cbn [fst].
  destruct (rnd_law w w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]).
  - destruct (rndc_law w true w' c true Hb E) as (_ & _ & _ & HF & _). cbn [b2n] in HF. lia.
  - lia.
Qed.
Lemma reach m : forall u s, okG s -> (2 * length u + N.to_nat (nfrz (u ++ s)) <= m)%nat ->
  exists n, (n <= m)%nat /\ okG (itw n (u ++ s)).
Proof.
  induction m as [|m IH]; intros u s Hs Hm.
  - destruct u; [|cbn [length] in Hm; lia]. exists O. split; [lia|exact Hs].
  - destruct u as [|y u'] eqn:EU; [exists O; split; [lia|exact Hs]|]. rewrite <- EU in *.
    assert (Hne : u <> []) by (subst u; discriminate). clear EU y u'.
    destruct (bfree_or_split u) as [Hb | (a & b & -> & Ha)].
    + destruct (exists_last Hne) as (u0 & x & ->).
      assert (Hb0 : ~ In pBp u0) by (intro; apply Hb, in_or_app; left; assumption).
      assert (ER : rw ((u0 ++ [x]) ++ s) = fst (fst (rndc (snd (fst (rnd (x :: s)))) u0)) ++ rw (x :: s)).
      { rewrite <- app_assoc. cbn [app]. unfold rw at 1, rnd at 1. rewrite (rndc_app u0 (x :: s) true Hb0).
        unfold rw. fold (rnd (x :: s)). destruct (rnd (x :: s)) as [[t' c] e]. cbn [fst snd].
        destruct (rndc c u0) as [[u1 c1] e1]. reflexivity. }
      set (u1 := fst (fst (rndc (snd (fst (rnd (x :: s)))) u0))) in ER.
      assert (L1 : length u1 = length u0) by apply lin3c1_entry.rndc_len.
      pose proof (nfrz_rw ((u0 ++ [x]) ++ s)) as HF. rewrite ER in HF.
      rewrite length_app in Hm. cbn [length] in Hm.
      destruct (IH u1 (rw (x :: s)) (okG_rnd1 x s Hs) ltac:(lia)) as (n & Hn & Hok).
      exists (S n). split; [lia|]. cbn [itw]. rewrite ER. exact Hok.
    + assert (ER : rw ((a ++ pBp :: b) ++ s) = (fst (fst (rndc false a)) ++ pC :: b) ++ s).
      { rewrite <- !app_assoc. cbn [app]. unfold rw, rnd. rewrite (rndc_split a (b ++ s) true Ha).
        destruct (rndc false a) as [[a1 c1] e1]. reflexivity. }
      set (a1 := fst (fst (rndc false a))) in ER.
      assert (L1 : length a1 = length a) by apply lin3c1_entry.rndc_len.
      assert (HF : (nfrz (rw ((a ++ pBp :: b) ++ s)) < nfrz ((a ++ pBp :: b) ++ s))%N).
      { unfold rw. destruct (rnd ((a ++ pBp :: b) ++ s)) as [[w' c] e] eqn:E. cbn [fst].
        destruct (rnd_law _ w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]); [|lia].
        exfalso. apply Hb. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
      rewrite ER in HF. rewrite !length_app in Hm. cbn [length] in Hm.
      destruct (IH (a1 ++ pC :: b) s Hs) as (n & Hn & Hok).
      { rewrite length_app. cbn [length]. lia. }
      exists (S n). split; [lia|]. cbn [itw]. rewrite ER. exact Hok.
Qed.
Theorem reachG w : exists n, (n <= 2 * length w + N.to_nat (nfrz w))%nat /\ (n <= 3 * length w)%nat /\ okG (itw n w).
Proof.
  destruct (reach (2 * length w + N.to_nat (nfrz w)) w [] I) as (n & Hn & Hok).
  { rewrite app_nil_r. lia. }
  rewrite app_nil_r in Hok. exists n. pose proof (nfrz_len w). split; [exact Hn|]. split; [lia|exact Hok].
Qed.
Lemma itw_add a : forall b w, itw (a + b) w = itw b (itw a w).
Proof. induction a as [|a IH]; intros b w; [reflexivity|]. cbn [Nat.add itw]. apply IH. Qed.
Corollary reach_ge w n : (3 * length w <= n)%nat -> okG (itw n w).
Proof.
  intro H. destruct (reachG w) as (k & _ & Hk & Hok).
  replace n with (k + (n - k))%nat by lia. rewrite itw_add. apply okG_itw. exact Hok.
Qed.
