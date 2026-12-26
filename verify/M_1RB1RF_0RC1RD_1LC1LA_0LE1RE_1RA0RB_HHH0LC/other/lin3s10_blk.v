From L3 Require lin3e1b_fastphi2 lin3s22_wide lin3s9_blk.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s8_bor.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma valW_le_app u v : valW v <= valW (u ++ v).
Proof. induction u as [|x u IH]; cbn [app valW]; lia. Qed.
Theorem blk_split u : forall v r, okW (u ++ v) -> NF u -> r <= valW v ->
  blkN (length u + length v) (valW (u ++ v) - valW v + r) = u ++ blkN (length v) r.
Proof.
  induction u as [|x u IH]; intros v r Hok Hn Hr.
  - cbn [length app Nat.add]. f_equal. lia.
  - inversion Hn as [|y w Hnx Hnu]; subst. cbn [app] in Hok. destruct Hok as [Hok _].
    pose proof (okW_blk _ Hok) as [Hlt _]. rewrite length_app in Hlt.
    pose proof (valW_le_app u v) as Hle.
    pose proof (IH v r Hok Hnu Hr) as E.
    cbn [length app valW]. rewrite length_app.
    set (l := LpN (length u + length v)) in *.
    set (rest := valW (u ++ v) - valW v + r) in *.
    assert (Hrest : rest < l) by (unfold rest; lia).
    replace (offp x l + valW (u ++ v) - valW v + r) with (offp x l + rest) by (unfold rest; lia).
    cbn [Nat.add blkN]. fold l.
    destruct x; cbn [nfz] in Hnx; try discriminate; cbn [offp].
    +
      destruct (N.eqb_spec (3 * l + 2 + rest) 0); [lia|].
      destruct (N.leb_spec (3 * l + 2 + rest) l); [lia|].
      destruct (N.leb_spec (3 * l + 2 + rest) (2 * l)); [lia|].
      destruct (N.eqb_spec (3 * l + 2 + rest) (2 * l + 1)); [lia|].
      destruct (N.leb_spec (3 * l + 2 + rest) (3 * l + 1)); [lia|].
      replace (3 * l + 2 + rest - 3 * l - 2) with rest by lia. rewrite E. reflexivity.
    +
      destruct (N.eqb_spec (2 * l + 2 + rest) 0); [lia|].
      destruct (N.leb_spec (2 * l + 2 + rest) l); [lia|].
      destruct (N.leb_spec (2 * l + 2 + rest) (2 * l)); [lia|].
      destruct (N.eqb_spec (2 * l + 2 + rest) (2 * l + 1)); [lia|].
      destruct (N.leb_spec (2 * l + 2 + rest) (3 * l + 1)); [|lia].
      replace (2 * l + 2 + rest - 2 * l - 2) with rest by lia. rewrite E. reflexivity.
    +
      destruct (N.eqb_spec (l + 1 + rest) 0); [lia|].
      destruct (N.leb_spec (l + 1 + rest) l); [lia|].
      destruct (N.leb_spec (l + 1 + rest) (2 * l)); [|lia].
      replace (l + 1 + rest - l - 1) with rest by lia. rewrite E. reflexivity.
    +
      destruct (N.eqb_spec (1 + rest) 0); [lia|].
      destruct (N.leb_spec (1 + rest) l); [|lia].
      replace (1 + rest - 1) with rest by lia. rewrite E. reflexivity.
Qed.
Lemma valW_repD k : valW (repeat pD k) = N.of_nat k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat valW offp]. lia. Qed.
Definition valTop (u : list ps) (k : nat) : N :=
  (lin3s9_blk.TvF (u ++ repeat pD k) + sD (u ++ repeat pD k)) / 3 - N.of_nat k.
Lemma valTop_eq u k v : length v = k -> valW (u ++ v) - valW v = valTop u k.
Proof.
  intro Hk. unfold valTop, lin3s9_blk.TvF. rewrite lin3s9_blk.rv_eq, <- lin3s9_blk.Tv_ofdig4, <- T_rel.
  rewrite N.mul_comm, N.div_mul by lia.
  pose proof (val_mid u v (repeat pD k) ltac:(rewrite repeat_length; exact Hk)) as E.
  rewrite valW_repD in E. pose proof (valW_le_app u v). lia.
Qed.
Fixpoint nfAbove (fuel k : nat) (r : N) : option (list ps) :=
  match fuel with
  | O => None
  | S f => let w := blkN k r in if nfb w then Some w else nfAbove f k (r + 1)
  end.
Definition blkMidChk (P k : nat) (rho : N) (u : list ps) : option (list ps) :=
  if (Nat.eqb (length u + k) P && nfb u)%bool then
    let b := valTop u k in
    if b <=? rho then
      let r := rho - b in
      if r <? LpN k then
        match nfAbove 64 k r with
        | Some v' =>
          if (Nat.eqb (length v') k && nfb v' && (r <=? valW v') &&
              critb8 P (lin3s9_blk.TvF (u ++ v')) (sD (u ++ v')))%bool
          then Some (u ++ blkN k r) else None
        | None => None
        end
      else None
    else None
  else None.
Theorem blkMidChk_ok P k rho u w : blkMidChk P k rho u = Some w -> blkN P rho = w.
Proof.
  unfold blkMidChk.
  destruct (Nat.eqb (length u + k) P && nfb u)%bool eqn:E1; [|discriminate].
  apply andb_prop in E1 as [E1 Hu]. apply Nat.eqb_eq in E1. apply nfb_NF in Hu.
  destruct (N.leb_spec (valTop u k) rho) as [Hb|]; [|discriminate].
  destruct (N.ltb_spec (rho - valTop u k) (LpN k)) as [Hr|]; [|discriminate].
  destruct (nfAbove 64 k (rho - valTop u k)) as [v'|]; [|discriminate].
  destruct (Nat.eqb (length v') k && nfb v' && (rho - valTop u k <=? valW v') &&
            critb8 P (lin3s9_blk.TvF (u ++ v')) (sD (u ++ v')))%bool eqn:E2; [|discriminate].
  intro H. injection H as <-.
  apply andb_prop in E2 as [E2 Hc]. apply andb_prop in E2 as [E2 Hle]. apply andb_prop in E2 as [Hk Hv].
  apply Nat.eqb_eq in Hk. apply nfb_NF in Hv. apply N.leb_le in Hle.
  assert (HN : NF (u ++ v')) by (apply NF_app; auto).
  assert (HL : length (u ++ v') = P) by (rewrite length_app; lia).
  unfold lin3s9_blk.TvF in Hc. rewrite lin3s9_blk.rv_eq, <- lin3s9_blk.Tv_ofdig4 in Hc.
  pose proof (critb8_ok _ _ HN HL Hc) as Hok.
  pose proof (blk_split u v' (rho - valTop u k) Hok Hu Hle) as E.
  rewrite (valTop_eq u k v' Hk), Hk in E.
  replace (valTop u k + (rho - valTop u k)) with rho in E by lia.
  rewrite <- E1. exact E.
Qed.
Definition uCand (P k : nat) (rho s : N) : list ps :=
  let ds := digN ((3 * rho - s) / 4 ^ N.of_nat (S k)) in
  map pairOf (lin3s9_blk.rv (ds ++ repeat 0 (P - k - length ds)%nat)).
Definition uCands (P k : nat) (rho : N) : list (list ps) :=
  let u1 := uCand P k rho 0 in
  let u2 := uCand P k rho (sD u1) in
  let u3 := uCand P k rho (sD u2) in
  let u4 := uCand P k rho (sD u3) in
  [u3; u4].
Fixpoint firstMid (P k : nat) (rho : N) (us : list (list ps)) : option (list ps) :=
  match us with
  | [] => None
  | u :: us' => match blkMidChk P k rho u with Some w => Some w | None => firstMid P k rho us' end
  end.
Lemma firstMid_ok P k rho us w : firstMid P k rho us = Some w -> blkN P rho = w.
Proof.
  induction us as [|u us IH]; cbn [firstMid]; [discriminate|].
  destruct (blkMidChk P k rho u) as [w'|] eqn:E; [intro H; injection H as <-; exact (blkMidChk_ok _ _ _ _ _ E)|exact IH].
Qed.
Definition KMID : nat := 8.
Definition blkD (P : nat) (rho : N) : list ps :=
  match lin3s9_blk.blkTop P rho with
  | Some w => w
  | None =>
    match lin3s9_blk.firstOK P rho (lin3s9_blk.cands P rho) with
    | Some w => w
    | None =>
      match firstMid P KMID rho (uCands P KMID rho) with
      | Some w => w
      | None =>
        match lin3s22_wide.firstG P rho with
        | Some w => w
        | None => lin3e1b_fastphi2.blkW2 P rho
        end
      end
    end
  end.
Theorem blkD_eq P rho : blkD P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof.
  rewrite <- lin3s9_blk.blkC_eq. unfold blkD, lin3s9_blk.blkC.
  rewrite lin3e1b_fastphi2.blkW2_eq, blkW_fast, lin3b1_jump.blkFast_eq.
  destruct (lin3s9_blk.blkTop P rho); [reflexivity|].
  destruct (lin3s9_blk.firstOK P rho (lin3s9_blk.cands P rho)); [reflexivity|].
  destruct (firstMid P KMID rho (uCands P KMID rho)) as [w|] eqn:E; [exact (eq_sym (firstMid_ok _ _ _ _ _ E))|].
  destruct (lin3s22_wide.firstG P rho) as [w|] eqn:E2; [|reflexivity].
  exact (eq_sym (lin3s22_wide.firstG_ok _ _ _ E2)).
Qed.
Definition blkE (P : nat) (rho : N) : list ps :=
  match P with
  | S p => if rho =? 0 then pDp :: blkD p (LpF p - 1) else blkD P rho
  | O => blkD P rho
  end.
Theorem blkE_eq P rho : blkE P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof.
  unfold blkE. destruct P as [|p]; [apply blkD_eq|].
  destruct (N.eqb_spec rho 0) as [->|]; [|apply blkD_eq].
  rewrite blkD_eq, !lin3e1b_fastphi2.blkW2_eq, !blkW_fast, !lin3b1_jump.blkFast_eq, lin3e0_fastphi.LpF_eq.
  reflexivity.
Qed.
