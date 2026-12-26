From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3s5_absorb lin3s5_child lin3s5_vdesc lin3s9_fresh.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s3_ret lin3s7_blk lin3s7_cells lin3s10_lm.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition isBp (x : ps) : bool := match x with pBp => true | _ => false end.
Definition vcl (W : list ps) : nat := if existsb isBp W then 0 else 4.
Lemma existsb_notin w : ~ In pBp w -> existsb isBp w = false.
Proof.
  induction w as [|x w IH]; intro H; [reflexivity|]. cbn [existsb].
  assert (Hx : x <> pBp) by (intro; apply H; left; congruence).
  rewrite IH by (intro; apply H; right; assumption). destruct x; try congruence; reflexivity.
Qed.
Lemma existsb_in u v : existsb isBp (u ++ pBp :: v) = true.
Proof. rewrite existsb_app. cbn [existsb isBp]. rewrite orb_true_r. reflexivity. Qed.
Theorem bridgeVc H w x : Forall (fun y => y <= 1) H ->
  roundT (enc (vbody H (w ++ [x]))) (vtail (w ++ [x])) =
  let '(w', c, e) := rnd (w ++ [x]) in Some (enc (vbodyc c H w'), vtail w', vcl (w ++ [x])).
Proof.
  intros HH. unfold vbody, vtail. rewrite removelast_snoc, last_snoc.
  change (enc (2 :: H ++ dg w ++ [phi_ x])) with (Tp :: T1 :: enc (H ++ dg w ++ [phi_ x])).
  unfold roundT. rewrite !enc_app. change [3%nat] with (stk [1%nat]). rewrite sw01 by exact HH. cbn [app].
  assert (HV : forall c, addLast c (1%nat :: H) <> []) by (intro c; apply addLast_ne; discriminate).
  destruct (bfree_or_split w) as [Hb | (u & v & -> & Hu)].
  2: {
    unfold vcl. rewrite <- app_assoc. cbn [app]. rewrite existsb_in.
    unfold rnd. rewrite rndc_split by exact Hu.
    rewrite dg_app, enc_app, <- app_assoc.
    rewrite (sw_pairs u (1%nat :: H) _) by (discriminate || exact Hu).
    destruct (rndc false u) as [[u1 c1] e1].
    set (V := addLast c1 (1%nat :: H) ++ dg u1).
    assert (HVn : V <> []) by (unfold V; intro Hn; apply app_eq_nil in Hn; destruct Hn as [Hn _]; exact (HV c1 Hn)).
    cbn [dg pdig enc dt repeat app sweepE].
    replace (3 <=? 3) with true by reflexivity. cbn [Nat.sub repeat app].
    rewrite walk_stk by (try exact HVn; reflexivity).
    unfold vbodyc, vtail.
    replace (u1 ++ pC :: v ++ [x]) with ((u1 ++ pC :: v) ++ [x]) by (rewrite <- app_assoc; reflexivity).
    rewrite removelast_snoc, last_snoc. cbn [tl0]. f_equal. f_equal. f_equal.
    unfold V. rewrite inc_head_addLast, dg_app, !enc_app. cbn [dg pdig enc dt app repeat].
    rewrite ?enc_app. cbn [enc dt app repeat]. rewrite <- !app_assoc. cbn [app]. reflexivity. }
  assert (Ev : vcl (w ++ [x]) = if isBp x then 0 else 4).
  { unfold vcl. rewrite existsb_app, existsb_notin by exact Hb. cbn [existsb orb]. rewrite orb_false_r. reflexivity. }
  rewrite Ev.
  rewrite (sw_pairs w (1%nat :: H) _) by (discriminate || exact Hb).
  pose proof (rndc_carry w Hb) as Hc.
  destruct (rndc false w) as [[w1 c1] e1] eqn:E1.
  set (V := addLast c1 (1%nat :: H) ++ dg w1).
  assert (HVn : V <> []) by (unfold V; intro Hn; apply app_eq_nil in Hn; destruct Hn as [Hn _]; exact (HV c1 Hn)).
  destruct (stk_ne_split V HVn) as (s0 & K0 & HK1 & HK2).
  unfold rnd.
  destruct x; cbn [isBp].
  - rewrite rndc_snoc by (try exact Hb; discriminate). cbn [cy]. rewrite E1.
    cbn [phi_ plo tailOf enc dt repeat app sweepE]. cbn [endT].
    fold_stk. rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate).
    unfold vbodyc. rewrite removelast_snoc, last_snoc. cbn [tl0 pre pinc phi_ plo tailOf].
    unfold V. rewrite <- app_assoc, inc_head_addLast, !enc_app. cbn [enc dt repeat app]. rewrite app_nil_r. reflexivity.
  - rewrite rndc_snoc by (try exact Hb; discriminate). cbn [cy]. rewrite E1.
    cbn [phi_ plo tailOf enc dt repeat app sweepE]. cbn [endT].
    fold_stk. rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate).
    unfold vbodyc. rewrite removelast_snoc, last_snoc. cbn [tl0 pre pinc phi_ plo tailOf].
    unfold V. rewrite <- app_assoc, inc_head_addLast, !enc_app. cbn [enc dt repeat app]. rewrite app_nil_r. reflexivity.
  - rewrite (rndc_split w []) by exact Hb. rewrite E1.
    cbn [phi_ plo tailOf enc dt repeat app sweepE]. cbn [endT Nat.leb Nat.sub repeat app].
    rewrite walk_stk by (try exact HVn; reflexivity).
    unfold vbodyc. rewrite removelast_snoc, last_snoc. cbn [tl0 phi_ plo tailOf].
    unfold V. rewrite inc_head_addLast, !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc. reflexivity.
  - rewrite rndc_snoc by (try exact Hb; discriminate). cbn [cy]. rewrite E1.
    cbn [phi_ plo tailOf enc dt repeat app sweepE]. cbn [endT].
    fold_stk. rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate).
    unfold vbodyc. rewrite removelast_snoc, last_snoc. cbn [tl0 pre pinc phi_ plo tailOf].
    unfold V. rewrite <- app_assoc, inc_head_addLast, !enc_app. cbn [enc dt repeat app]. rewrite app_nil_r. reflexivity.
  - rewrite rndc_snoc by (try exact Hb; discriminate). cbn [cy]. rewrite E1.
    cbn [phi_ plo tailOf enc dt repeat app sweepE]. cbn [endT].
    fold_stk. rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate).
    unfold vbodyc. rewrite removelast_snoc, last_snoc. cbn [tl0 pre pinc phi_ plo tailOf].
    unfold V. rewrite <- app_assoc, inc_head_addLast, !enc_app. cbn [enc dt repeat app]. rewrite app_nil_r. reflexivity.
  - rewrite rndc_snoc by (try exact Hb; discriminate). cbn [cy].
    destruct (rndc true w) as [[w2 c2] e2]. destruct Hc as [_ Hc].
    cbn [phi_ plo tailOf enc dt repeat app sweepE]. rewrite HK1. cbn [endT].
    cbn [Nat.leb Nat.eqb]. rewrite <- HK2. fold_stk.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate).
    unfold vbodyc. rewrite removelast_snoc, last_snoc. cbn [tl0 pre pinc phi_ plo tailOf].
    unfold V. rewrite Hc, <- app_assoc, inc_head_addLast, !enc_app. cbn [enc dt repeat app]. rewrite app_nil_r. reflexivity.
Qed.
Corollary roundV_cells H W : Forall (fun y => y <= 1) H -> W <> [] ->
  exists Y T', roundT (enc (vbody H W)) (vtail W) = Some (Y, T', vcl W).
Proof.
  intros HH HW. destruct (exists_last HW) as [w [x ->]]. rewrite (bridgeVc H w x HH).
  destruct (rnd (w ++ [x])) as [[w' c] e]. eauto.
Qed.
Lemma vcl_top j w : vcl (repeat pA j ++ w) = vcl w.
Proof. unfold vcl. rewrite existsb_app. replace (existsb isBp (repeat pA j)) with false; [reflexivity|].
  induction j as [|j IH]; [reflexivity|]. exact IH. Qed.
Lemma removelast_app_ne {A} (u w : list A) : w <> [] -> removelast (u ++ w) = u ++ removelast w.
Proof. intro H. apply removelast_app. exact H. Qed.
Lemma last_app_ne {A} (u w : list A) d : w <> [] -> last (u ++ w) d = last w d.
Proof.
  intro H. induction u as [|a u IH]; [reflexivity|]. cbn [app].
  rewrite <- IH. destruct (u ++ w) eqn:E; [apply app_eq_nil in E; destruct E; congruence|]. reflexivity.
Qed.
Lemma cellsD_dgA j : lin3s5_child.cellsD (dg (repeat pA j)) = (7 * j)%nat.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app lin3s5_child.cellsD]. lia. Qed.
Definition cQV (H : list nat) (w : list ps) : nat := (lin3s5_child.cellsD (vbody H w) + tlen (vtail w))%nat.
Lemma cQV_top H j w : w <> [] -> cQV H (repeat pA j ++ w) = (7 * j + cQV H w)%nat.
Proof.
  intro Hw. unfold cQV, vbody, vtail. rewrite removelast_app_ne, last_app_ne by exact Hw.
  rewrite dg_app, !lin3s9_fresh.cellsD_cons, !lin3s7_cells.cellsD_app, cellsD_dgA. lia.
Qed.
Theorem usedEndVQ0 q : lin3s5_vdesc.usedEndVQ q = 0%nat.
Proof.
  unfold lin3s5_vdesc.usedEndVQ, lin3s5_vdesc.endFV, lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2.
  rewrite N.eqb_refl. cbn [fst snd]. unfold vbody. cbn [app]. rewrite !lin3s9_fresh.cellsD_cons. lia.
Qed.
Local Open Scope N_scope.
Lemma blkW2_N P rho : lin3e1b_fastphi2.blkW2 P rho = blkN P rho.
Proof. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq. reflexivity. Qed.
Lemma phiV_fresh1 p : (1 <= p)%nat ->
  lin3e1b_fastphi2.phiVONW2 p (2 * lin3e0_fastphi.LpF p - 1) =
  (vbody [0%nat] (blkN p (LpN p - 2)), vtail (blkN p (LpN p - 2))).
Proof.
  intro Hp. destruct p as [|p']; [lia|].
  assert (H5 : 5 <= LpN (S p')) by (rewrite LpN_S; pose proof (LpN_pos p'); lia).
  unfold lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (2 * LpN (S p') - 1) 0) as [E|_]; [lia|].
  destruct (N.leb_spec (2 * LpN (S p') - 1) (LpN (S p'))) as [E|_]; [lia|].
  cbn [fst snd]. rewrite blkW2_N. do 3 f_equal; lia.
Qed.
Lemma phiV_fresh0 q : lin3e1b_fastphi2.phiVONW2 q 0 = (vbody [2%nat] (blkN q (LpN q - 1)), vtail (blkN q (LpN q - 1))).
Proof.
  unfold lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2. rewrite N.eqb_refl.
  cbn [fst snd]. rewrite blkW2_N, lin3e0_fastphi.LpF_eq. reflexivity.
Qed.
Lemma phiV_fresh2 q : (1 <= q)%nat ->
  lin3e1b_fastphi2.phiVONW2 q (lin3s9_fresh.sF q) = (vbody [0%nat] (blkN q (LpN q - 3)), vtail (blkN q (LpN q - 3))).
Proof.
  intro Hq. destruct q as [|p']; [lia|].
  assert (H5 : 5 <= LpN (S p')) by (rewrite LpN_S; pose proof (LpN_pos p'); lia).
  unfold lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2, lin3s9_fresh.sF. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (2 * LpN (S p') - 2) 0) as [E|_]; [lia|].
  destruct (N.leb_spec (2 * LpN (S p') - 2) (LpN (S p'))) as [E|_]; [lia|].
  cbn [fst snd]. rewrite blkW2_N. do 3 f_equal; lia.
Qed.
Lemma blkN_ne p rho : (1 <= p)%nat -> blkN p rho <> [].
Proof. intros Hp E. apply (f_equal (@length ps)) in E. rewrite blkN_length in E. cbn in E. lia. Qed.
Local Close Scope N_scope.
Definition vflevelB (q : nat) (s : N) : option N :=
  match roundT (lin3s5_vdesc.XVF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))
               (lin3s5_vdesc.TVF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1)) with
  | Some (_, _, c) => Some (lin3s5_vdesc.usedWQ (FVO q) s s + N.of_nat (lin3s5_vdesc.usedEndVQ q) + N.of_nat c)%N
  | None => None
  end.
Lemma vflevelB_eq q s G :
  lin3s5_vdesc.vflevel q s G = match vflevelB q s with Some b => if (b <=? G)%N then Some b else None | None => None end.
Proof. unfold lin3s5_vdesc.vflevel, vflevelB. destruct (roundT _ _) as [[[? ?] ?]|]; reflexivity. Qed.
Definition freshVB (q p : nat) : N :=
  let j := N.of_nat (q - p) in
  let j1 := N.of_nat (q - 1 - p) in
  let lp := LpN p in
  let s := (2 * lin3e0_fastphi.LpF q - 2)%N in
  (3 * s + N.of_nat (cQV [2%nat] (blkN p (lp - (1 + j)))) - N.of_nat (cQV [0%nat] (blkN p (lp - (3 + j))))
   + N.of_nat (vcl (blkN p (lp - (2 + j1)))))%N.
Theorem vflevelB_fresh q p : (2 <= q)%nat -> lin3s9_fresh.findp 64 1 q = Some p ->
  vflevelB q (lin3s9_fresh.sF q) = Some (freshVB q p).
Proof.
  intros Hq Hp. destruct (lin3s9_fresh.findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  unfold vflevelB, lin3s5_vdesc.XVF, lin3s5_vdesc.TVF.
  rewrite phiV_fresh1 by lia. cbn [fst snd].
  pose proof (lin3s9_fresh.blk_top (q - 1 - p) p 2 ltac:(lia)) as EC.
  replace (q - 1 - p + p)%nat with (q - 1)%nat in EC by lia.
  destruct (roundV_cells [0%nat] (blkN (q - 1) (LpN (q - 1) - 2)) ltac:(repeat constructor) (blkN_ne (q - 1) (LpN (q - 1) - 2) ltac:(lia)))
    as (Y & T' & ER).
  rewrite ER, usedEndVQ0. f_equal.
  unfold lin3s5_vdesc.usedWQ, lin3s5_absorb.cellsQ. cbn [lin3e1b_fastphi2.phiFNW2].
  replace (lin3s9_fresh.sF q - lin3s9_fresh.sF q)%N with 0%N by lia.
  rewrite phiV_fresh0, phiV_fresh2 by lia. cbn [fst snd].
  pose proof (lin3s9_fresh.blk_top (q - p) p 1 ltac:(lia)) as EA.
  pose proof (lin3s9_fresh.blk_top (q - p) p 3 ltac:(lia)) as EB.
  replace (q - p + p)%nat with q in EA, EB by lia.
  fold (cQV [2%nat] (blkN q (LpN q - 1))). fold (cQV [0%nat] (blkN q (LpN q - 3))).
  rewrite EA, EB, EC, !cQV_top, vcl_top by (apply blkN_ne; lia).
  unfold freshVB, lin3s9_fresh.sF. rewrite lin3e0_fastphi.LpF_eq.
  replace (N.of_nat (q - p) + 1)%N with (1 + N.of_nat (q - p))%N by lia.
  replace (N.of_nat (q - p) + 3)%N with (3 + N.of_nat (q - p))%N by lia.
  replace (N.of_nat (q - 1 - p) + 2)%N with (2 + N.of_nat (q - 1 - p))%N by lia.
  set (a := cQV [2%nat] (blkN p (LpN p - (1 + N.of_nat (q - p))))).
  set (b := cQV [0%nat] (blkN p (LpN p - (3 + N.of_nat (q - p))))).
  lia.
Qed.
Definition vflevelBF (q : nat) (s : N) : option N :=
  if (Nat.leb 2 q && N.eqb s (2 * lin3e0_fastphi.LpF q - 2))%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p => Some (freshVB q p)
    | None => vflevelB q s
    end
  else vflevelB q s.
Theorem vflevelBF_eq q s : vflevelBF q s = vflevelB q s.
Proof.
  unfold vflevelBF. destruct (Nat.leb_spec 2 q) as [H2|]; [|reflexivity].
  destruct (N.eqb_spec s (2 * lin3e0_fastphi.LpF q - 2)) as [Es|]; [|reflexivity]. cbn [andb].
  destruct (lin3s9_fresh.findp 64 1 q) as [p|] eqn:Hp; [|reflexivity].
  rewrite lin3e0_fastphi.LpF_eq in Es. subst s. symmetry. apply vflevelB_fresh; assumption.
Qed.
Fixpoint vdescA (fuel q : nat) (s n G0 A : N) (acc : list N) : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, A, acc)
  | S f =>
    if Nat.leb 2 q then
      match vflevelBF q s with
      | Some b => if (A + b <=? G0)%N then
                    vdescA f (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N G0 (A + b)%N
                           (2%N :: (6 + 3 * s + n)%N :: acc)
                  else (q, s, n, A, acc)
      | None => (q, s, n, A, acc)
      end
    else (q, s, n, A, acc)
  end.
Theorem vdescA_eq fuel : forall q s n G0 A acc, (A <= G0)%N ->
  let '(q', s', n', A', acc') := vdescA fuel q s n G0 A acc in
  lin3s5_vdesc.vdescF fuel q s n (G0 - A)%N acc = (q', s', n', (G0 - A')%N, acc').
Proof.
  induction fuel as [|f IH]; intros q s n G0 A acc HA; cbn [vdescA lin3s5_vdesc.vdescF]; [reflexivity|].
  destruct (Nat.leb 2 q); [|reflexivity].
  rewrite vflevelB_eq, vflevelBF_eq. destruct (vflevelB q s) as [b|]; [|reflexivity].
  destruct (N.leb_spec (A + b) G0) as [Hb|Hb].
  - replace (b <=? G0 - A)%N with true by (symmetry; apply N.leb_le; lia).
    replace (G0 - A - b)%N with (G0 - (A + b))%N by lia. apply IH. lia.
  - replace (b <=? G0 - A)%N with false by (symmetry; apply N.leb_gt; lia). reflexivity.
Qed.
Definition vdesc_out_v13 (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * N) :=
  match vdec v with
  | Some (FVO q, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO q) s)) &&
        tail_eqb (vT v) (snd (phiv (vphi v) (FVO q) s)))%bool then
      match vdescA q q s (vn v) G 0%N [] with
      | (q', s', n', A', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (lin3s3_ret.stackN acc' ++ vL0 v) n' (lin3s5_vdesc.XVF q' s') (lin3s5_vdesc.TVF q' s')
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Lemma vdesc_out_v13_eq v G Rt : vdesc_out_v13 v G Rt = vdesc_out_v v G Rt.
Proof.
  unfold vdesc_out_v13, vdesc_out_v. destruct (vdec v) as [[[P T'|P T'|P|q] s]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity].
  pose proof (vdescA_eq q q s (vn v) G 0%N [] ltac:(lia)) as E.
  destruct (vdescA q q s (vn v) G 0%N []) as [[[[q' s'] n'] A'] acc'].
  rewrite N.sub_0_r in E. rewrite E. reflexivity.
Qed.
Definition try_vdesc2_v13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | [] => vdesc_out_v13 v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | (S0, G) :: Rt => vdesc_out_v13 v G (Some Rt)
  | _ => None
  end.
Theorem try_vdesc2_v13_eq v c : try_vdesc2_v13 v c = try_vdesc2_v v c.
Proof.
  unfold try_vdesc2_v13, try_vdesc2_v. destruct (vR v) as [|[[] G] Rt]; rewrite ?vdesc_out_v13_eq; reflexivity.
Qed.
