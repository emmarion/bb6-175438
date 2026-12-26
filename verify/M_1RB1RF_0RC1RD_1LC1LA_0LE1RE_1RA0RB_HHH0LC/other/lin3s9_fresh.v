From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3s5_absorb lin3s5_child lin3s5_vdesc lin3s6_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s3_ret lin3s3_fdesc lin3s7_blk lin3s7_cells.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma LpN_le_S p : LpN p <= LpN (S p).
Proof. rewrite LpN_S. lia. Qed.
Lemma LpN_mono j : forall p, LpN p <= LpN (j + p)%nat.
Proof.
  induction j as [|j IH]; intro p; [cbn; lia|].
  replace (S j + p)%nat with (S (j + p)) by lia. specialize (IH p). pose proof (LpN_le_S (j + p)). lia.
Qed.
Lemma blk_top1 p k : k + 1 <= LpN p -> blkN (S p) (LpN (S p) - k) = pA :: blkN p (LpN p - (k + 1)).
Proof.
  intro H. cbn [blkN]. rewrite LpN_S. set (l := LpN p) in *.
  repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.
  f_equal. f_equal. lia.
Qed.
Theorem blk_top j : forall p k, k + N.of_nat j <= LpN p ->
  blkN (j + p) (LpN (j + p) - k) = repeat pA j ++ blkN p (LpN p - (k + N.of_nat j)).
Proof.
  induction j as [|j IH]; intros p k H.
  - cbn [repeat app Nat.add]. f_equal. lia.
  - replace (S j + p)%nat with (S (j + p)) by lia.
    pose proof (LpN_mono j p).
    rewrite blk_top1 by lia. rewrite (IH p (k + 1)) by lia.
    cbn [repeat app]. f_equal. f_equal. f_equal. lia.
Qed.
Lemma cellsW_top j w : cellsW (repeat pA j ++ w) = N.of_nat j + cellsW w.
Proof. rewrite cellsW_app, cellsW_rep. cbn [ccl]. lia. Qed.
Lemma usedEnd0 q T : lin3s6_fdesc.usedEndF6 q T = 0%nat.
Proof.
  unfold lin3s6_fdesc.usedEndF6, cdiff, phiOF, lin3e1b_fastphi2.phiONW2.
  rewrite N.eqb_refl. cbn [enc]. rewrite !rl_app. cbn [dt repeat app rl rtl]. lia.
Qed.
Lemma cellsW_le w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma LpN_ge p : N.of_nat p + 1 <= LpN p.
Proof. induction p as [|p IH]; [cbn; lia|]. rewrite LpN_S. lia. Qed.
Definition sF (q : nat) : N := 2 * LpN q - 2.
Lemma cellsD_cons d D : lin3s5_child.cellsD (d :: D) = (d + 3 + lin3s5_child.cellsD D)%nat.
Proof. reflexivity. Qed.
Theorem usedWQ_fresh q T : (1 <= q)%nat ->
  lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q) + cellsW (blkN q (LpN q - 3))
  = 3 * sF q + 2 + cellsW (blkN q (LpN q - 1)).
Proof.
  intro Hq. destruct q as [|p]; [lia|].
  assert (H5 : 5 <= LpN (S p)) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  unfold lin3s5_vdesc.usedWQ, lin3s5_absorb.cellsQ. cbn [lin3e1b_fastphi2.phiFNW2 fst snd].
  replace (sF (S p) - sF (S p)) with 0 by lia.
  unfold lin3e1b_fastphi2.phiONW2. rewrite N.eqb_refl.
  rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (sF (S p)) 0) as [E|_]; [unfold sF in E; lia|].
  destruct (N.leb_spec (sF (S p)) (LpN (S p))) as [E|_]; [unfold sF in E; lia|].
  replace (sF (S p) - LpN (S p) - 1) with (LpN (S p) - 3) by (unfold sF; lia).
  rewrite !lin3e1b_fastphi2.blkW2_eq, !lin3e0_fastphi.blkW_fast, !blkFast_eq.
  rewrite !cellsD_cons, !lin3s7_cells.cellsD_app, !cellsD_cons.
  pose proof (lin3s7_cells.cellsD_dg (blkN (S p) (LpN (S p) - 1))) as E1.
  pose proof (lin3s7_cells.cellsD_dg (blkN (S p) (LpN (S p) - 3))) as E2.
  rewrite !blkN_length in E1, E2. cbn [lin3s5_child.cellsD] in *.
  pose proof (cellsW_le (blkN (S p) (LpN (S p) - 3))) as E3. rewrite blkN_length in E3.
  pose proof (LpN_ge (S p)). unfold sF. lia.
Qed.
Lemma rnd_top_end j w : snd (rnd (repeat pA j ++ w)) = snd (rnd w).
Proof.
  induction j as [|j IH]; [reflexivity|]. cbn [repeat app].
  rewrite rnd_cons by discriminate. cbn [snd]. exact IH.
Qed.
Theorem round_fresh q T : (T = tE \/ T = t1) -> (1 <= q)%nat ->
  exists Y T', roundT (enc (phiOF q (2 * lin3e0_fastphi.LpF q - 1))) T =
               Some (Y, T', if snd (rnd (blkN q (LpN q - 2))) then 4%nat else 0%nat).
Proof.
  intros HT Hq. destruct q as [|p]; [lia|].
  assert (H5 : 5 <= LpN (S p)) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  unfold phiOF, lin3e1b_fastphi2.phiONW2. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (2 * LpN (S p) - 1) 0) as [E|_]; [lia|].
  destruct (N.leb_spec (2 * LpN (S p) - 1) (LpN (S p))) as [E|_]; [lia|].
  replace (2 * LpN (S p) - 1 - LpN (S p) - 1) with (LpN (S p) - 2) by lia.
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq.
  pose proof (bridge [0%nat] (blkN (S p) (LpN (S p) - 2)) T ltac:(repeat constructor) HT) as B.
  cbn [app] in B. rewrite B.
  destruct (rnd (blkN (S p) (LpN (S p) - 2))) as [[w' c] e]. cbn [snd]. eauto.
Qed.
Local Close Scope N_scope.
Fixpoint findp (fuel p q : nat) : option nat :=
  match fuel with
  | O => None
  | S f => if Nat.ltb p q then
             if N.leb (N.of_nat (3 + (q - p))) (LpN p) then Some p else findp f (S p) q
           else None
  end.
Lemma findp_spec fuel : forall p q p', findp fuel p q = Some p' ->
  (p <= p')%nat /\ (p' < q)%nat /\ (N.of_nat (3 + (q - p')) <= LpN p')%N.
Proof.
  induction fuel as [|f IH]; intros p q p' H; cbn [findp] in H; [discriminate|].
  destruct (Nat.ltb_spec p q); [|discriminate].
  destruct (N.leb_spec (N.of_nat (3 + (q - p))) (LpN p)).
  - injection H as <-. split; [lia|]. split; assumption.
  - destruct (IH _ _ _ H) as (G1 & G2 & G3). split; [lia|]. split; assumption.
Qed.
Local Open Scope N_scope.
Definition freshB (q p : nat) : N :=
  let j := N.of_nat (q - p) in
  let lp := LpN p in
  let cA := j + cellsW (blkN p (lp - (1 + j))) in
  let cB := j + cellsW (blkN p (lp - (3 + j))) in
  let c := if snd (rnd (blkN p (lp - (2 + (j - 1))))) then 4 else 0 in
  (N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + cA - cB + c).
Lemma shiftl_LpN q : N.shiftl 1 (N.of_nat (2 * q + 3)) = 6 * LpN q + 2.
Proof.
  rewrite N.shiftl_1_l. induction q as [|q IH]; [reflexivity|].
  rewrite LpN_S. replace (N.of_nat (2 * S q + 3)) with (N.of_nat (2 * q + 3) + 2) by lia.
  rewrite N.pow_add_r. lia.
Qed.
Definition flevel9 (q : nat) (T : tailT) (s G : N) : option N :=
  if ((s =? 2 * lin3e0_fastphi.LpF q - 2) && (tail_eqb T tE || tail_eqb T t1))%bool then
    match findp 64 1 q with
    | Some p => let b := freshB q p in if b <=? G then Some b else None
    | None => lin3s6_fdesc.flevel6 q T s G
    end
  else lin3s6_fdesc.flevel6 q T s G.
Theorem freshB_eq q T p G : (T = tE \/ T = t1) -> findp 64 1 q = Some p ->
  lin3s6_fdesc.flevel6 q T (sF q) G = (if freshB q p <=? G then Some (freshB q p) else None).
Proof.
  intros HT Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  unfold lin3s6_fdesc.flevel6.
  destruct (round_fresh (q - 1) T HT ltac:(lia)) as (Y & T' & ER). rewrite ER.
  rewrite usedEnd0. pose proof (usedWQ_fresh q T ltac:(lia)) as EU.
  assert (Eq : q = ((q - p) + p)%nat) by lia.
  assert (Eq1 : (q - 1)%nat = ((q - 1 - p) + p)%nat) by lia.
  pose proof (blk_top (q - p) p 1 ltac:(lia)) as EA.
  pose proof (blk_top (q - p) p 3 ltac:(lia)) as EB.
  pose proof (blk_top (q - 1 - p) p 2 ltac:(lia)) as EC.
  rewrite <- Eq in EA, EB. rewrite <- Eq1 in EC.
  rewrite EA, EB, !cellsW_top in EU. rewrite EC, rnd_top_end.
  assert (EF : freshB q p = lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q) + N.of_nat 0 +
                N.of_nat (if snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p))))) then 4 else 0)).
  { unfold freshB. rewrite shiftl_LpN.
    replace (2 + (N.of_nat (q - p) - 1)) with (2 + N.of_nat (q - 1 - p)) by lia.
    replace (1 + N.of_nat (q - p)) with (N.of_nat (q - p) + 1) in * by lia.
    replace (3 + N.of_nat (q - p)) with (N.of_nat (q - p) + 3) in * by lia.
    replace (1 + N.of_nat (q - p)) with (N.of_nat (q - p) + 1) by lia.
    unfold sF in *. pose proof (LpN_pos q).
    set (U := lin3s5_vdesc.usedWQ (FO q T) (2 * LpN q - 2) (2 * LpN q - 2)) in *.
    change (N.of_nat 0) with 0. change (N.of_nat 4) with 4.
    destruct (snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p)))))); [change (N.of_nat 4) with 4 | change (N.of_nat 0) with 0]; lia. }
  replace (N.of_nat (q - 1 - p) + 2) with (2 + N.of_nat (q - 1 - p)) by lia.
  rewrite <- EF. reflexivity.
Qed.
Lemma tail_or T : (tail_eqb T tE || tail_eqb T t1)%bool = true -> T = tE \/ T = t1.
Proof. intro E. apply orb_prop in E as [E|E]; apply tail_eqb_eq in E; [left|right]; exact E. Qed.
Theorem flevel9_eq q T s G : flevel9 q T s G = lin3s6_fdesc.flevel6 q T s G.
Proof.
  unfold flevel9.
  destruct (N.eqb_spec s (2 * lin3e0_fastphi.LpF q - 2)) as [Es|]; [|reflexivity].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool eqn:ET; [|reflexivity]. cbn [andb].
  destruct (findp 64 1 q) as [p|] eqn:Hp; [|reflexivity].
  rewrite lin3e0_fastphi.LpF_eq in Es. subst s.
  symmetry. apply (freshB_eq q T p G (tail_or T ET) Hp).
Qed.
Fixpoint fdesc9 (fuel q : nat) (T : tailT) (s n G : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, G, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevel9 q T s G with
      | Some b => fdesc9 f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N (G - b)%N
                        (2%N :: (6 + 3 * s + n)%N :: acc)
      | None => (q, s, n, G, acc)
      end
    else (q, s, n, G, acc)
  end.
Lemma fdesc9_eq fuel : forall q T s n G acc, fdesc9 fuel q T s n G acc = lin3s6_fdesc.fdesc6 fuel q T s n G acc.
Proof.
  induction fuel as [|f IH]; intros; [reflexivity|]. cbn [fdesc9 lin3s6_fdesc.fdesc6]. rewrite flevel9_eq.
  destruct (Nat.leb 2 q); [|reflexivity]. destruct (lin3s6_fdesc.flevel6 q T s G); [apply IH|reflexivity].
Qed.
Definition fdesc_out9 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (G : N) (Rt : option (list run))
  : option (rcfg * N) :=
  match decodeW Dg T with
  | Some (FO q Tq, s) =>
    if (Nat.leb 2 q && N.leb s (2 * lin3e0_fastphi.LpF q) && list_nat_eqb Dg (phiOF q s))%bool then
      match fdesc9 q q T s n G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (stackN acc' ++ L0) n' (enc (phiOF q' s')) T
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_out9_eq n L0 Dg T G Rt : fdesc_out9 n L0 Dg T G Rt = lin3s6_fdesc.fdesc_out6 n L0 Dg T G Rt.
Proof.
  unfold fdesc_out9, lin3s6_fdesc.fdesc_out6. destruct (decodeW Dg T) as [[[q Tq|q Tq|q|q] s]|]; try reflexivity.
  rewrite fdesc9_eq. reflexivity.
Qed.
Definition try_fdesc9 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        if (tail_eqb T tE || tail_eqb T t1)%bool then
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => fdesc_out9 n L0 Dg T G (Some Rt)
        | Some [] => fdesc_out9 n L0 Dg T (N.shiftl 1 (N.of_nat (2 * length Dg + 8))) None
        | _ => None
        end
        else None
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_fdesc9_eq c : try_fdesc9 c = lin3s6_fdesc.try_fdesc6 c.
Proof.
  unfold try_fdesc9, lin3s6_fdesc.try_fdesc6. destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity.
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (tail_eqb T tE || tail_eqb T t1)%bool; [|reflexivity].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] G] Rt]|]; try reflexivity;
    apply fdesc_out9_eq.
Qed.
Theorem try_fdesc9_sound c c' k : try_fdesc9 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. rewrite try_fdesc9_eq. apply lin3s6_fdesc.try_fdesc6_sound. Qed.
