(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb c6_to_m1_ucert d20_to_d39_inst
 d27_to_e65_tail d40_to_r20_jumpc d42_to_e55_reent e16_to_e16_chk e17_to_e19_step r13_to_r13_tlaw r13_to_s11_train r3_junc_to_macro s2_f1_to_f1
 s5_to_s6_dd s9_to_s10_phi.
From L3 Require lin3s4_sweep3.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s13_vfresh.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s3_ret lin3s7_blk lin3s7_cells lin3s10_lm.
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
End lin3s13_vfresh.

Module lin3s2_ax.
Import lin3r_rules lin3b2_rle lin3b2_sim lin3d1_sim6 lin3d1_level2 lin3d38_level0 lin3s2_level0.
Definition AXcap : N := 2 ^ 100.
Definition AXloc : list run := preA ++ normM ((S0, gD + 4)%N :: rle_cells Dw).
Definition AXin : rcfg := (C, LL0, S1, AXloc ++ [(S0, AXcap)]).
Definition AXK : positive := 11970.
Definition AXout : rcfg := Eval vm_compute in fst (sim6 AXK AXin).
Lemma AXout_eq : fst (sim6 AXK AXin) = AXout.
Proof. vm_compute. reflexivity. Qed.
Theorem AX_frame r : exists t, denoteF AXin r -[tm]->> t / denoteF AXout r.
Proof.
  destruct (sim6 AXK AXin) as [c' n] eqn:E.
  pose proof AXout_eq as H. rewrite E in H. cbn [fst] in H. subst c'.
  destruct (sim6_sound AXK AXin AXout n E r) as (t & _ & Ht). exists t. exact Ht.
Qed.
Definition AXq := let '(q, _, _, _) := AXout in q.
Definition AXL := let '(_, l, _, _) := AXout in l.
Definition AXs := let '(_, _, s, _) := AXout in s.
Definition AXR := let '(_, _, _, r) := AXout in r.
Lemma AXout_split : AXout = (AXq, AXL, AXs, AXR).
Proof. reflexivity. Qed.
Lemma ntn_sub a b : (a <= b)%N -> N.to_nat a + N.to_nat (b - a) = N.to_nat b.
Proof. intro H. lia. Qed.
Definition try_AX (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    if runs_eqb LL LL0 then
    match strip AXloc RR with
    | Some ((S0, G) :: Rr) =>
      if (AXcap <=? G)%N then Some ((AXq, AXL, AXs, AXR ++ pushm S0 (G - AXcap) Rr), 0%N)
      else None
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma AX_frame2 r : exists t, denoteF AXin r -[tm]->> t / denoteF (AXq, AXL, AXs, AXR) r.
Proof. rewrite <- AXout_split. apply AX_frame. Qed.
Lemma frame_apply (L0 Lc : list run) (cap : N) (q' : Q) (L' : list run) (s' : Sym) (R' : list run) G Rr :
  (forall r, exists t, denoteF (C, L0, S1, Lc ++ [(S0, cap)]) r -[tm]->> t / denoteF (q', L', s', R') r) ->
  (cap <= G)%N -> LB (denote (C, L0, S1, Lc ++ (S0, G) :: Rr)) (denote (q', L', s', R' ++ pushm S0 (G - cap) Rr)) 0.
Proof.
  intros HF HG. destruct (HF ([S0]^^(N.to_nat (G - cap)) *> den Rr 0inf)) as (t & H).
  rewrite !denoteF_eq in H. rewrite !denote_eq. exists t. split; [apply Nat.le_0_l|].
  rewrite !den_app, pushm_den. rewrite den_app in H. cbn [den] in H |- *.
  rewrite app_lpow_add, ntn_sub in H by exact HG. exact H.
Qed.
Lemma AX_run G Rr : (AXcap <= G)%N ->
  LB (denote (C, LL0, S1, AXloc ++ (S0, G) :: Rr)) (denote (AXq, AXL, AXs, AXR ++ pushm S0 (G - AXcap) Rr)) 0.
Proof. exact (frame_apply LL0 AXloc AXcap AXq AXL AXs AXR G Rr AX_frame2). Qed.
Theorem try_AX_sound c c' k : try_AX c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_AX]; try discriminate.
  destruct (runs_eqb LL LL0) eqn:EL; [|discriminate]. apply runs_eqb_eq in EL. subst LL.
  destruct (strip AXloc RR) as [[|[[] G] Rr]|] eqn:ES; try discriminate.
  destruct (N.leb_spec AXcap G) as [HG|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES. subst RR. exact (AX_run G Rr HG).
Qed.
End lin3s2_ax.

Module lin3s4_ret2.
Import lin3r_round lin3b2_rle lin3b2_sim lin3d38_level0 lin3s2_level0 lin3s3_ret lin3s3_walk.
Definition bigF : nat := Nat.pow 2 40.
Definition try_ret2 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, (S0, a) :: Rr) =>
    if (2 <=? a)%N then
      match parseTop bigF LL with
      | Some Tk => Some ((C, LL0, S1, preB ++ retV Tk (pushm S0 (a - 2) Rr)), 0%N)
      | None => None
      end
    else None
  | _ => None
  end.
Theorem try_ret2_sound c c' k : try_ret2 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_ret2]; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate.
  destruct (N.leb_spec 2 a) as [Ha|]; [|discriminate].
  destruct (parseTop bigF LL) as [Tk|] eqn:EP; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (parseTop_spec _ _ _ EP) as [-> HF].
  apply LB_of_progress, ret_run; assumption.
Qed.
End lin3s4_ret2.

Module lin3s12_sweep.
Import lin3b2_rle lin3s2_train lin3s2_level0 lin3s2_ax lin3s2_frame lin3s2_f1 lin3s3_vdesc lin3s3_contact lin3s4_sim lin3s4_sweep3.
Fixpoint swp3S (R : list run) : option (list nat * N * list run) :=
  match R with
  | (S1, a) :: (S0, g) :: R' =>
    if (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool then
      let m := N.to_nat (a / 3 - 1) in
      if N.eqb g 1 then
        match R' with
        | (S1, _) :: _ => match swp3S R' with
                          | Some (ms, g2, R2) => Some (m :: ms, g2, R2)
                          | None => Some ([m], g, R') end
        | _ => Some ([m], g, R')
        end
      else if N.ltb 1 g then Some ([m], g, R') else None
    else None
  | _ => None
  end.
Lemma swp3_S n : forall R, length R <= n -> swp3 n R = swp3S R.
Proof.
  induction n as [|n IH]; intros R HL.
  - destruct R; [reflexivity|cbn in HL; lia].
  - destruct R as [|[[] a] [|[[] g] R']]; try reflexivity.
    cbn [swp3 swp3S]. cbn [length] in HL.
    destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool; [|reflexivity].
    destruct (N.eqb g 1); [|reflexivity].
    destruct R' as [|[[] a1] R2]; try reflexivity.
    rewrite IH by (cbn [length] in *; lia). reflexivity.
Qed.
Definition try_sweep3F (c : rcfg) : option (rcfg * N) :=
  match c with
  | (B, LL, S0, RR) =>
    match swp3S RR with
    | Some (ms, g, R') => Some ((B, pushOuts ms LL, S0, pushn S0 (g - 1) R'), N.of_nat (cnt ms))
    | None => None
    end
  | _ => None
  end.
Theorem try_sweep3F_eq c : try_sweep3F c = try_sweep3 c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity. cbn [try_sweep3F try_sweep3].
  rewrite (swp3_S (length RR) RR (le_n _)). reflexivity.
Qed.
End lin3s12_sweep.

Module lin3s13_reent.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s10_phi lin3s10_lm lin3s12_aend lin3s13_konst.
Local Open Scope Z_scope.
Definition c1F13 (P : nat) : Z := 2 * Z.of_nat P + Z.of_nat (SW13 P) + 4.
Lemma c1F13_eq P : c1F13 P = lin3m2_rcfg.c1F P.
Proof. unfold c1F13, lin3m2_rcfg.c1F. rewrite SW13_eq. reflexivity. Qed.
Local Close Scope Z_scope.
Definition try_aend4_vF13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let q0 := (lin3m2_rcfg.nmk Rt - 1)%nat in
      match lin3s4_aend.hcm q0 Rt with
      | Some ((S0, Gd) :: Rr) =>
        match aendChkG P ((Z.of_N G - lin3s9_uo.UoQ P) + c1F13 P)%Z q0 2 with
        | Some (wb, _, u) =>
          if (N.of_nat (4 + u) <=? Gd)%N then
            let XB := (2 :: dg wb ++ [0])%nat in
            Some (lm_out (vL0 v) (lin3m2_rcfg.nBN (vDg v) XB G q0 u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  else None.
Lemma try_aend4_vF13_eq v c : try_aend4_vF13 v c = try_aend4_vF v c.
Proof. unfold try_aend4_vF13, try_aend4_vF. rewrite c1F13_eq. reflexivity. Qed.
End lin3s13_reent.

Module lin3e4_loc.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s4_sim lin3s10_core lin3s10_lm lin3s11_tape lin3s11_frame lin3s12_aend
 lin3s12_sweep lin3s13_konst lin3s13_reent lin3s13_fdacc.
Definition WLoc (f : mac) : Prop :=
  forall c c' k, f c = Some (c', k) -> forall X, LB (denote (appR c X)) (denote (appR c' X)) k.
Definition orM (f g : mac) : mac := fun c => match f c with Some r => Some r | None => g c end.
Lemma orM_wloc f g : WLoc f -> WLoc g -> WLoc (orM f g).
Proof.
  intros Hf Hg c c' k. unfold orM. destruct (f c) as [[c1 k1]|] eqn:E.
  - intro H. injection H as <- <-. exact (Hf _ _ _ E).
  - exact (Hg c c' k).
Qed.
Definition ifM (b : rcfg -> bool) (f : mac) : mac := fun c => if b c then f c else None.
Lemma denote_R q LL s R1 R2 : den R1 0inf = den R2 0inf -> denote (q, LL, s, R1) = denote (q, LL, s, R2).
Proof. intro H. rewrite !denote_eq, H. reflexivity. Qed.
Theorem wloc_of (f m : mac) : MSound m ->
  (forall c c' k X, f c = Some (c', k) -> exists c'', m (appR c X) = Some (c'', k) /\ denote c'' = denote (appR c' X)) ->
  WLoc f.
Proof.
  intros Hm Hl c c' k H X. destruct (Hl c c' k X H) as (c'' & E1 & E2).
  rewrite <- E2. exact (Hm _ _ _ E1).
Qed.
Definition gV (gv : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : mac := fun c =>
  match mklmvS c with Some v => if guard v then gv v c else None | None => None end.
Definition LocalVD (gv : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : Prop :=
  forall v c c2 c' k X, guard v = true -> gv v c = Some (c', k) ->
    exists c'', gv (vapp v X) c2 = Some (c'', k) /\ denote c'' = denote (appR c' X).
Lemma LocalV_D gv guard : LocalV gv guard -> LocalVD gv guard.
Proof. intros H v c c2 c' k X Hg E. exists (appR c' X). split; [exact (H v c c2 c' k X Hg E)|reflexivity]. Qed.
Theorem gV_wloc gv guard (m : mac) : MSound m -> (forall c v, mklmv c = Some v -> gv v c = m c) ->
  LocalVD gv guard -> WLoc (gV gv guard).
Proof.
  intros Hm Heq Hl c c' k H X. unfold gV in H.
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (guard v) eqn:Eg; [|discriminate].
  destruct (mklmvS_spec _ _ E) as [_ HX].
  destruct (Hl v c (appR c X) c' k X Eg H) as (c'' & E1 & E2).
  rewrite (Heq _ _ (HX X)) in E1. rewrite <- E2. exact (Hm _ _ _ E1).
Qed.
Definition len1 (R : list run) : bool := match R with _ :: _ => true | [] => false end.
Lemma len1_ne R : len1 R = true -> R <> [].
Proof. destruct R; cbn; congruence. Qed.
Lemma pushn_app' b n R X : len1 R = true -> pushn b n (R ++ X) = pushn b n R ++ X.
Proof. intro H. apply pushn_app, len1_ne, H. Qed.
Lemma len2_len1 R : len2 R = true -> len1 R = true.
Proof. destruct R as [|? [|]]; cbn; congruence. Qed.
Lemma app_cons_assoc (a : run) A B : (a :: A) ++ B = a :: (A ++ B).
Proof. reflexivity. Qed.
Ltac vsimpl := cbn [vapp vn vL0 vDg vT vR vX vdec vphi vP vmem] in *.
Definition childG (v : lmv) : bool :=
  match vdec v with
  | Some (FE Pb _, _) =>
    match vR v with
    | (S0, _) :: R1 => match strip (rle_cells (WOvC Pb)) R1 with Some ((S0, _) :: Rt) => len1 Rt | _ => false end
    | _ => false
    end
  | _ => false
  end.
Lemma child_local fs fu fc : LocalVD (try_child10F_v fs fu fc) childG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold childG in Hg. unfold try_child10F_v in H |- *. vsimpl.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try discriminate.
  destruct (_ && _ && _ && _)%bool; [|discriminate].
  destruct (vR v) as [|[[] gbc] R1]; try discriminate. cbn [app].
  destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|] eqn:ES; try discriminate.
  rewrite (strip_app _ _ _ X ES). cbn [app].
  destruct (lin3s9_child.childRun9 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; [|discriminate].
  destruct (_ && _)%bool; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact Hg. reflexivity.
Qed.
Theorem child_wloc : WLoc (gV (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG).
Proof.
  apply (gV_wloc _ _ lin3s9_child.try_child10).
  - exact lin3s9_child.try_child10_sound.
  - intros c v Hv. rewrite (try_child10F_v_eq _ _ _ c v Hv). reflexivity.
  - apply child_local.
Qed.
Definition bcovfG (v : lmv) : bool :=
  match vR v with (S0, _) :: Rt => len1 Rt | _ => false end.
Lemma bcovf_local : LocalVD try_bcovf_v bcovfG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold bcovfG in Hg. unfold try_bcovf_v in H |- *. vsimpl.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try discriminate.
  destruct (_ && _ && _ && _)%bool; [|discriminate].
  destruct (vR v) as [|[[] G0] Rt]; try discriminate. cbn [app lin3m3_ovf.blankfix] in H |- *.
  destruct (usedOvC Pb rho <=? G0)%N; [|discriminate].
  injection H as <- <-. cbn [appR]. rewrite app_cons_assoc, <- app_assoc, pushn_app' by exact Hg. reflexivity.
Qed.
Theorem bcovf_wloc : WLoc (gV try_bcovf_v bcovfG).
Proof.
  apply (gV_wloc _ _ lin3m3_ovf.try_bcovf).
  - exact lin3m3_ovf.try_bcovf_sound.
  - exact (fun c v Hv => try_bcovf_v_eq c v Hv).
  - exact bcovf_local.
Qed.
Lemma deathRuns_app y KdP n P Rt X : len1 Rt = true ->
  lin3m2_rcfg.deathRuns y KdP n P Rt ++ X = lin3m2_rcfg.deathRuns y KdP n P (Rt ++ X).
Proof.
  intro H. unfold lin3m2_rcfg.deathRuns. cbn [app]. rewrite <- app_assoc. cbn [app].
  rewrite pushn_app' by exact H. reflexivity.
Qed.
Definition deathG (v : lmv) : bool := match vR v with (S0, _) :: Rt => len1 Rt | _ => false end.
Lemma death_local : LocalVD try_death3_v deathG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold deathG in Hg.
  unfold try_death3_v, death_quick_v, try_deathK_v in H |- *. vsimpl.
  destruct (vR v) as [|[[] G] Rt]; try discriminate. cbn [app].
  destruct (negb _); [discriminate|].
  destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (Z.leb _ _); [|discriminate].
  injection H as <- <-. cbn [appR]. rewrite deathRuns_app by exact Hg. reflexivity.
Qed.
Theorem death_wloc : WLoc (gV try_death3_v deathG).
Proof.
  apply (gV_wloc _ _ lin3s6_kd.try_death3).
  - exact lin3s6_kd.try_death3_sound.
  - exact (fun c v Hv => try_death3_v_eq c v Hv).
  - exact death_local.
Qed.
Lemma hcm_app k : forall R R' X, lin3s4_aend.hcm k R = Some R' ->
  lin3m2_rcfg.nmk R = S k /\ lin3m2_rcfg.nmk (R ++ X) = S k /\ lin3s4_aend.hcm k (R ++ X) = Some (R' ++ X).
Proof.
  induction k as [|k IH]; intros R R' X H;
    destruct R as [|[[] m] [|[[] g] R'']]; cbn [lin3s4_aend.hcm] in H; try discriminate;
    destruct (N.eqb m 6 && N.eqb g _)%bool eqn:E; try discriminate;
    cbn [app lin3s4_aend.hcm]; rewrite E;
    (assert (Hm : m = 6%N) by (apply andb_prop in E as [E1 _]; apply N.eqb_eq; exact E1)); subst m;
    cbn [lin3m2_rcfg.nmk]; rewrite N.eqb_refl.
  - rewrite (strip_app _ _ _ X H). apply strip_spec in H. subst R''. unfold lin3m2_rcfg.ddRuns. cbn. auto.
  - destruct (IH _ _ X H) as (E1 & E2 & E3). rewrite E1, E2, E3. auto.
Qed.
Definition aendG (v : lmv) : bool :=
  match vR v with
  | (S0, _) :: Rt =>
    match lin3s4_aend.hcm (lin3m2_rcfg.nmk Rt - 1) Rt with Some ((S0, _) :: Rr) => len1 Rr | _ => false end
  | _ => false
  end.
Lemma aend_local : LocalVD try_aend4_vF13 aendG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold aendG in Hg. unfold try_aend4_vF13 in H |- *. vsimpl.
  destruct (N.eqb (vn v) 2); [|discriminate]. destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] Rt]; try discriminate. cbn [app].
  destruct (lin3s4_aend.hcm (lin3m2_rcfg.nmk Rt - 1) Rt) as [[|[[] Gd] Rr]|] eqn:Eh; try discriminate.
  destruct (hcm_app _ _ _ X Eh) as (E1 & E2 & E3).
  rewrite E2, <- E1, E3. cbn [app].
  destruct (aendChkG _ _ _ _) as [[[wb x] u]|]; [|discriminate].
  destruct (_ <=? Gd)%N; [|discriminate].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact Hg. reflexivity.
Qed.
Theorem aend_wloc : WLoc (gV try_aend4_vF13 aendG).
Proof.
  apply (gV_wloc _ _ lin3s4_aend.try_aend4).
  - exact lin3s4_aend.try_aend4_sound.
  - intros c v Hv. rewrite try_aend4_vF13_eq, try_aend4_vF_eq. exact (try_aend4_v_eq c v Hv).
  - exact aend_local.
Qed.
Lemma twalk_app T U Cc W n : forall R e acc e' acc' R' X, (length R <= n)%nat ->
  lin3s2_train.twalk T U Cc W e R acc = (e', acc', R') -> len2 R' = true ->
  lin3s2_train.twalk T U Cc W e (R ++ X) acc = (e', acc', R' ++ X).
Proof.
  induction n as [|n IH]; intros R e acc e' acc' R' X Hl H H2.
  - destruct R; [|cbn in Hl; lia]. cbn in H. injection H as _ _ <-. discriminate.
  - destruct R as [|[[] k] R1].
    + cbn in H. injection H as _ _ <-. discriminate.
    + cbn [lin3s2_train.twalk app] in H |- *. injection H as <- <- <-. reflexivity.
    + destruct R1 as [|[[] Hh] R2].
      * cbn in H. injection H as _ _ <-. discriminate.
      * cbn [app]. cbn [lin3s2_train.twalk] in H |- *.
        destruct (lin3s2_train.twOK T U Cc W k e Hh).
        -- apply IH; [cbn in Hl; lia | exact H | exact H2].
        -- injection H as <- <- <-. reflexivity.
      * cbn [lin3s2_train.twalk app] in H |- *. injection H as <- <- <-. reflexivity.
Qed.
Definition trainG (v : lmv) : bool :=
  match vR v with
  | (S0, G) :: Rt =>
    let '(T', U, Cc, W) := konst13 (vP v) in
    let '(e', acc, R') := lin3s2_train.twalk T' U Cc W (Z.of_N G - U) Rt [] in len2 R'
  | _ => false
  end.
Lemma train_local : LocalVD try_train_v13 trainG.
Proof.
  apply LocalV_D. intros v c c2 c' k X Hg H. unfold trainG in Hg. unfold try_train_v13 in H |- *. vsimpl.
  destruct (N.eqb (vn v) 2); [|discriminate]. destruct (vmem v && tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] Rt]; try discriminate. cbn [app].
  destruct (konst13 (vP v)) as [[[T' U] Cc] W].
  destruct (lin3s2_train.twalk T' U Cc W (Z.of_N G - U) Rt []) as [[e' acc] R'] eqn:Ew.
  rewrite (twalk_app _ _ _ _ (length Rt) _ _ _ _ _ _ X (le_n _) Ew Hg).
  destruct acc as [|a acc]; [discriminate|].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by (apply len2_len1, Hg).
  reflexivity.
Qed.
Theorem train_wloc : WLoc (gV try_train_v13 trainG).
Proof.
  apply (gV_wloc _ _ lin3s2_train.try_train).
  - exact lin3s2_train.try_train_sound.
  - intros c v Hv. rewrite try_train_v13_eq. exact (try_train_v_eq c v Hv).
  - exact train_local.
Qed.
Lemma wtakeC_app n : forall R acc w h R' X, lin3s4_ident.wtakeC n R acc = Some (w, h, R') ->
  lin3s4_ident.wtakeC n (R ++ X) acc = Some (w, h, R' ++ X).
Proof.
  induction n as [|n IH]; intros R acc w h R' X H; [discriminate|].
  destruct R as [|[[] h0] R]; cbn [lin3s4_ident.wtakeC app] in H |- *; [discriminate| |].
  - destruct (8 <? h0)%N; [injection H as <- <- <-; reflexivity|].
    destruct (h0 =? 0)%N; [discriminate|]. exact (IH _ _ _ _ _ X H).
  - destruct (64 <? h0)%N; [discriminate|]. destruct (h0 =? 0)%N; [discriminate|]. exact (IH _ _ _ _ _ X H).
Qed.
Definition identG (c : rcfg) : bool :=
  let '(_, _, _, RR) := c in
  match parse7R RR with
  | Some (Dg, T, _ :: _ :: _) =>
    match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
    | Some Rt => match lin3s4_ident.wtakeC 64 Rt [] with Some (_, _, R') => len1 R' | None => false end
    | None => false
    end
  | _ => false
  end.
Theorem ident_wloc : WLoc (ifM identG lin3s4_ident.try_ident).
Proof.
  apply (wloc_of _ lin3s4_ident.try_ident lin3s4_ident.try_ident_sound).
  intros c c' k X H. unfold ifM in H. destruct (identG c) eqn:Hg; [|discriminate].
  exists (appR c' X). split; [|reflexivity].
  destruct c as [[[q LL] s] RR]. unfold identG in Hg.
  destruct q, s; cbn [lin3s4_ident.try_ident] in H; try discriminate. cbn [appR lin3s4_ident.try_ident].
  destruct (left_split LL) as [[n L0]|]; [|discriminate].
  rewrite parse7_R in H |- *.
  destruct (parse7R RR) as [[[Dg T] R2]|] eqn:Ep; [|discriminate].
  destruct R2 as [|r1 [|r2 R2]]; try discriminate.
  rewrite (parse7R_app _ _ _ _ X Ep) by (cbn; lia).
  destruct (strip _ RR) as [Rt|] eqn:Es; [|discriminate]. rewrite (strip_app _ _ _ X Es).
  destruct (lin3s4_ident.wtakeC 64 Rt []) as [[[w h] R']|] eqn:Ew; [|discriminate].
  rewrite (wtakeC_app _ _ _ _ _ _ X Ew).
  destruct w as [|w0 w]; [discriminate|].
  destruct (lin3m3_chain.tokz _ _ _) as [[Y T']|]; [|discriminate].
  destruct (lin3m3_chain.sym_list_eqb _ _); [|discriminate].
  destruct (lin3s4_iter.itl _ _ _ _ _ _) as [[[Zz T''] kk] u].
  destruct (Nat.leb 1 kk); [|discriminate].
  injection H as <- <-. rewrite lm_out_app, pushn_app' by exact Hg. reflexivity.
Qed.
Lemma try_sweep3F_sound : MSound try_sweep3F.
Proof. intros c c' k. rewrite try_sweep3F_eq. apply lin3s4_sweep3.try_sweep3_sound. Qed.
Lemma retV_cong Tk : forall V V' r r', den V r = den V' r' ->
  den (lin3s3_ret.retV Tk V) r = den (lin3s3_ret.retV Tk V') r'.
Proof.
  induction Tk as [|t Tk IH]; intros V V' r r' H; cbn [lin3s3_ret.retV]; [exact H|].
  apply IH. rewrite !lin3s2_level0.pushm_den, H. reflexivity.
Qed.
Lemma retV_app_den A Tk n Rr X :
  den (A ++ lin3s3_ret.retV Tk (lin3s2_level0.pushm S0 n (Rr ++ X))) 0inf =
  den ((A ++ lin3s3_ret.retV Tk (lin3s2_level0.pushm S0 n Rr)) ++ X) 0inf.
Proof.
  rewrite <- app_assoc, !den_app. f_equal. apply retV_cong. rewrite !lin3s2_level0.pushm_den, den_app. reflexivity.
Qed.
Theorem ret2_wloc : WLoc lin3s4_ret2.try_ret2.
Proof.
  apply (wloc_of _ lin3s4_ret2.try_ret2 lin3s4_ret2.try_ret2_sound).
  intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; cbn [lin3s4_ret2.try_ret2] in H; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate. cbn [appR app lin3s4_ret2.try_ret2].
  destruct (2 <=? a)%N; [|discriminate].
  destruct (lin3s3_ret.parseTop lin3s4_ret2.bigF LL) as [Tk|]; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. cbn [appR]. apply denote_R. apply retV_app_den.
Qed.
Lemma try_L0B_sound : MSound lin3s2_level0.try_L0B.
Proof.
  intros c c' k H. apply lin3s2_level0.try_L0_sound. unfold lin3s2_level0.try_L0. rewrite H. reflexivity.
Qed.
Lemma try_L0A_sound : MSound lin3s2_level0.try_L0A.
Proof.
  intros c c' k. destruct c as [[[q LL] s] RR]. destruct q, s; cbn [lin3s2_level0.try_L0A]; try discriminate.
  destruct (lin3s2_level0.runs_eqb LL lin3s2_level0.LL0) eqn:EL; [|discriminate].
  apply lin3s2_level0.runs_eqb_eq in EL. subst LL.
  destruct (strip lin3s2_level0.preA RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  destruct (N.leb_spec (lin3s2_level0.NWN + 4) g) as [Hg|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in E. subst RR. apply lin3s2_level0.LB_of_progress, lin3s2_level0.L0A_run, Hg.
Qed.
Lemma pushm_app_den A b n Rr X :
  den (A ++ lin3s2_level0.pushm b n (Rr ++ X)) 0inf = den ((A ++ lin3s2_level0.pushm b n Rr) ++ X) 0inf.
Proof. rewrite <- app_assoc, !den_app, !lin3s2_level0.pushm_den, den_app. reflexivity. Qed.
Ltac redM f := cbv beta iota zeta delta [appR f] in *.
Theorem L0B_wloc : WLoc lin3s2_level0.try_L0B.
Proof.
  apply (wloc_of _ _ try_L0B_sound). intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; redM lin3s2_level0.try_L0B; try discriminate.
  destruct (lin3s2_level0.runs_eqb LL lin3s2_level0.LL0); [|discriminate].
  destruct (strip lin3s2_level0.preB RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R, pushm_app_den.
Qed.
Theorem L0A_wloc : WLoc lin3s2_level0.try_L0A.
Proof.
  apply (wloc_of _ _ try_L0A_sound). intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; redM lin3s2_level0.try_L0A; try discriminate.
  destruct (lin3s2_level0.runs_eqb LL lin3s2_level0.LL0); [|discriminate].
  destruct (strip lin3s2_level0.preA RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R. unfold lin3s2_level0.outAO.
  rewrite !app_assoc. apply pushm_app_den.
Qed.
Theorem L0_wloc : WLoc (orM lin3s2_level0.try_L0B lin3s2_level0.try_L0A).
Proof. apply orM_wloc; [exact L0B_wloc|exact L0A_wloc]. Qed.
Theorem AX_wloc : WLoc lin3s2_ax.try_AX.
Proof.
  apply (wloc_of _ _ lin3s2_ax.try_AX_sound). intros c c' k X H. destruct c as [[[q LL] s] RR].
  destruct q, s; redM lin3s2_ax.try_AX; try discriminate.
  destruct (lin3s2_level0.runs_eqb LL lin3s2_level0.LL0); [|discriminate].
  destruct (strip lin3s2_ax.AXloc RR) as [[|[[] g] Rr]|] eqn:E; try discriminate.
  rewrite (strip_app _ _ _ X E). cbv beta iota delta [app]. destruct (_ <=? g)%N; [|discriminate].
  injection H as <- <-. eexists. split; [reflexivity|]. apply denote_R, pushm_app_den.
Qed.
End lin3e4_loc.

Module lin3s13_resume.
Import lin3b2_rle lin3b2_sim lin3s4_sim lin3s10_lm lin3s12_aend lin3s12_sweep lin3s13_vfresh.
Definition try_resume13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if resumeGuard_v v then
    lin3s5_resume.seqM (move9_v v)
      (lin3s5_resume.orM lin3m3_ovf.try_bcovf (lin3s5_resume.orM lin3s9_child.try_child10 lin3s5_child.try_child2)) c
  else None.
Theorem try_resume13_sound v c c' k : mklmv c = Some v -> try_resume13 v c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  intros Hv. unfold try_resume13. destruct (resumeGuard_v v); [|discriminate].
  unfold lin3s5_resume.seqM. rewrite (move9_v_eq c v Hv).
  destruct (lin3e1b_sim9.move9 c) as [[c1 k1]|] eqn:E1; [|discriminate].
  destruct (lin3s5_resume.orM _ _ c1) as [[c2 k2]|] eqn:E2; [|discriminate].
  intro H. injection H as <- <-.
  apply (lin3e0_sim.LB_trans _ _ _ _ _ (lin3e1b_sim9.move9_sound _ _ _ E1)).
  revert E2. apply lin3s5_resume.orM_sound; [exact lin3m3_ovf.try_bcovf_sound|].
  apply lin3s5_resume.orM_sound; [exact lin3s9_child.try_child10_sound | exact lin3s5_child.try_child2_sound].
Qed.
End lin3s13_resume.

Module lin3s14_lmove.
Import Individual62 ES_v3 lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s10_lm lin3s2_level0 lin3s3_ret lin3s3_walk lin3s11_tape lin3s11_frame lin3s14_ltape
 lin3r4_loc List Arith Lia NArith Bool ListNotations.
Definition lsmac := lscfg -> option (lscfg * N).
Definition LSound (f : lsmac) : Prop := forall c c' k, f c = Some (c', k) -> LB (sdenL c) (sdenL c') k.
Definition setL0 (v : lmv) (L : list run) : lmv :=
  LMV (vn v) L (vDg v) (vT v) (vR v) (vX v) (vdec v) (vphi v) (vP v) (vmem v).
Lemma left_split_app LL n L0 X : left_split LL = Some (n, L0) -> (2 <= length LL)%nat ->
  left_split (LL ++ X) = Some (n, L0 ++ X).
Proof.
  destruct LL as [|[[] a] rest]; cbn [left_split length]; try discriminate; intros H Hl.
  cbn [app left_split]. destruct (N.eqb_spec a 2) as [->|Ha].
  - destruct rest as [|[[] k] rest]; cbn [length] in Hl; [lia| |]; cbn [app]; injection H as <- <-; reflexivity.
  - destruct (N.ltb_spec 2 a); [|discriminate]. injection H as <- <-. reflexivity.
Qed.
Definition len2 (L : list run) : bool := match L with _ :: _ :: _ => true | _ => false end.
Lemma len2_spec L : len2 L = true -> (2 <= length L)%nat.
Proof. destruct L as [|? [|? ?]]; cbn; try discriminate; lia. Qed.
Theorem mklmv_appL q LL s RR v X : mklmv (q, LL, s, RR) = Some v -> len2 LL = true ->
  mklmv (appL (q, LL, s, RR) X) = Some (setL0 v (vL0 v ++ X)).
Proof.
  intros H HL. apply len2_spec in HL. cbn [appL]. destruct q, s; cbn [mklmv] in *; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E; [|discriminate]. rewrite (left_split_app _ _ _ X E HL).
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip _ RR) as [R'|]; [|discriminate]. injection H as <-. reflexivity.
Qed.
Definition appLk (X : list run) (r : rcfg * N) : rcfg * N := (appL (fst r) X, snd r).
Ltac dmatch := repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
Lemma jump9_appL v X : try_jump9_v (setL0 v (vL0 v ++ X)) = option_map (appLk X) (try_jump9_v v).
Proof. unfold try_jump9_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. cbv zeta. dmatch; reflexivity. Qed.
Lemma round_appL n L0 X Y T R : try_round n (L0 ++ Y) X T R = option_map (appLk Y) (try_round n L0 X T R).
Proof. unfold try_round. dmatch; reflexivity. Qed.
Lemma sweep_appL n L0 X Y T R :
  lin3e1b_sim8.try_sweep n (L0 ++ Y) X T R = option_map (appLk Y) (lin3e1b_sim8.try_sweep n L0 X T R).
Proof.
  unfold lin3e1b_sim8.try_sweep. dmatch; try reflexivity.
  cbn [option_map appLk fst snd]. unfold lin3e1b_sim8.sweep_out, appLk, appL. cbv zeta. cbn [fst snd]. rewrite <- app_assoc. reflexivity.
Qed.
Theorem at_lm9_appL v c c2 X : at_lm9_v (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (at_lm9_v v c).
Proof.
  unfold at_lm9_v. rewrite jump9_appL. destruct (try_jump9_v v); [reflexivity|]. cbn [option_map].
  unfold setL0 at 1 2 3 4 5 6 7 8 9 10. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  rewrite round_appL. destruct (try_round _ _ _ _ _); [reflexivity|]. cbn [option_map].
  unfold setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. apply sweep_appL.
Qed.
Definition m9L (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmv c with
      | Some v => match at_lm9_v v c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
      | None => None
      end
    else None
  | _ => None
  end.
Theorem m9L_sound : LSound m9L.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [m9L].
  destruct c as [[[q LL] s] RR]. destruct (len2 LL) eqn:HL; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Hv; [|discriminate].
  destruct (at_lm9_v v (q, LL, s, RR)) as [[c1 k1]|] eqn:Ea; [|discriminate].
  intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Hv HL) as Hv2.
  pose proof (at_lm9_appL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) (matL ZL)) as E.
  rewrite Ea in E. cbn [option_map appLk fst snd] in E.
  rewrite (at_lm9_v_eq _ _ Hv2) in E. exact (lin3e1b_sim9.at_lm9_sound _ _ _ E).
Qed.
Lemma takeW_app nr : forall LL cs rest X, takeW nr LL = (cs, rest) -> rest <> [] -> takeW nr (LL ++ X) = (cs, rest ++ X).
Proof.
  induction nr as [|nr IH]; intros LL cs rest X H Hr.
  - destruct LL as [|[b n] L']; cbn [takeW] in H; [injection H as _ <-; congruence|].
    cbn [app takeW]. destruct (3 <=? n)%N; injection H as <- <-; reflexivity.
  - destruct LL as [|[b n] L']; cbn [takeW] in H; [injection H as _ <-; congruence|].
    cbn [app takeW]. destruct (n <=? BW)%N.
    + destruct (takeW nr L') as [cs0 rest0] eqn:E. injection H as <- <-.
      rewrite (IH _ _ _ X E Hr). reflexivity.
    + destruct (3 <=? n)%N; injection H as <- <-; reflexivity.
Qed.
Lemma pushn1_nonempty b L : L <> [] -> pushn b 1 L <> [].
Proof. destruct L as [|[b' k] L]; [congruence|]. intros _. cbn. destruct (sym_eqb b b'); discriminate. Qed.
Lemma pushL_app cs : forall L X, L <> [] -> pushL cs (L ++ X) = pushL cs L ++ X /\ pushL cs L <> [].
Proof.
  induction cs as [|b cs IH]; intros L X HL; [split; [reflexivity|exact HL]|].
  cbn [pushL fold_right]. fold (pushL cs (L ++ X)). fold (pushL cs L).
  destruct (IH L X HL) as [E HN]. rewrite E. split; [apply pushn_app, HN|apply pushn1_nonempty, HN].
Qed.
Definition locL0 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  let '(lw, Lr) := takeW NRW LL in
  match Lr with
  | [] => None
  | _ :: _ =>
    let '(rw, Rr) := takeW NRW RR in
    match lsearch LFUEL (q, lw, s, rw) 0 None with
    | Some (S n) =>
      match wsteps (S n) (q, lw, s, rw) with
      | Some (q', lw', s', rw') => Some ((q', pushL lw' Lr, s', pushL rw' Rr), N.of_nat (S n))
      | None => None
      end
    | _ => None
    end
  end.
Theorem locL0_sound c c' k X : locL0 c = Some (c', k) -> LB (denote (appL c X)) (denote (appL c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold locL0.
  destruct (takeW NRW LL) as [lw Lr] eqn:EL. destruct Lr as [|r0 Lr0]; [discriminate|].
  destruct (takeW NRW RR) as [rw Rr] eqn:ER.
  destruct (lsearch LFUEL (q, lw, s, rw) 0 None) as [[|n]|]; try discriminate.
  destruct (wsteps (S n) (q, lw, s, rw)) as [[[[q' lw'] s'] rw']|] eqn:Ew; [|discriminate].
  intro H. injection H as <- <-.
  pose proof (takeW_app _ _ _ _ X EL ltac:(discriminate)) as EL2.
  pose proof (wsteps_sound (den ((r0 :: Lr0) ++ X) 0inf) (den Rr 0inf) _ _ _ Ew) as Hm.
  exists (S n). split; [lia|]. cbn [appL].
  destruct (pushL_app lw' (r0 :: Lr0) X ltac:(discriminate)) as [EP _].
  rewrite !denote_eq, <- EP, !pushL_den, (takeW_den _ _ _ _ EL2), (takeW_den _ _ _ _ ER). exact Hm.
Qed.
Definition locL (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) => match locL0 c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
  | _ => None
  end.
Theorem locL_sound : LSound locL.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [locL].
  destruct (locL0 c) as [[c1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil. exact (locL0_sound _ _ _ _ E).
Qed.
Lemma matI_TRun W Z : matI (map TRun W ++ Z) = W ++ matI Z.
Proof. induction W as [|r W IH]; [reflexivity|]. cbn [map app matI]. rewrite IH. reflexivity. Qed.
Lemma pushm_app_den b n R Y z : den (pushm b n (R ++ Y)) z = den (pushm b n R) (den Y z).
Proof. rewrite !pushm_den, den_app. reflexivity. Qed.
Lemma Forall_app' (P : nat -> Prop) l1 l2 : Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof. intros H1 H2. apply Forall_app. split; assumption. Qed.
Lemma LB_eq a a' b b' k : a = a' -> b = b' -> LB a' b' k -> LB a b k.
Proof. intros -> ->. exact (fun h => h). Qed.
Lemma walkS_gen Tk1 Lr1 LL a Rr Z ZL : LL = stackN Tk1 ++ Lr1 -> Forall (le 2) (map N.to_nat Tk1) -> Tk1 <> [] ->
  (2 <= a)%N ->
  LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), ZL)) (sdenL (((C, Lr1, S1, pushm S0 2 (retV Tk1 (pushm S0 (a - 2) Rr))), Z), ZL)) 0.
Proof.
  intros EL1 HF1 HT Ha.
  eapply LB_eq; [| |apply (walk_gen Tk1 (Lr1 ++ matL ZL) a (Rr ++ matI Z) HT HF1 Ha)].
  - rewrite sdenL_eq, denote_eq, EL1, !den_app. cbn [den]. rewrite !den_app. reflexivity.
  - rewrite sdenL_eq, denote_eq, !den_app, !pushm_den, (retV_den_gen _ (pushm S0 (a - 2) (Rr ++ matI Z))),
      (retV_den_gen _ (pushm S0 (a - 2) Rr)), pushm_app_den. reflexivity.
Qed.
Lemma retV_pushm_app Tk1 a Rr Z :
  den (retV Tk1 (pushm S0 (a - 2) Rr)) (den (matI Z) 0inf) = den (retV Tk1 (pushm S0 (a - 2) (Rr ++ matI Z))) 0inf.
Proof. rewrite (retV_den_gen Tk1 (pushm S0 (a - 2) Rr)), (retV_den_gen Tk1 (pushm S0 (a - 2) (Rr ++ matI Z))), pushm_app_den. reflexivity. Qed.
Lemma right_node_eq Tk1 b m Tk2 V z :
  den (pushm S0 2 (retV Tk2 [])) (den (regRuns (b + m - 1) m) (den (retV Tk1 V) z)) =
  den (pushm S0 2 (retV (Tk1 ++ toksN b m ++ Tk2) V)) z.
Proof.
  rewrite !pushm_den. f_equal. rewrite !retV_app.
  rewrite (retV_den_gen Tk2 (retV (toksN b m) (retV Tk1 V))). f_equal.
  rewrite (retV_den_gen (toksN b m)), retV_toks, regRuns_den. reflexivity.
Qed.
Lemma walkS_node Tk1 b m Tk2 Lr2 ZL2 LL ZL1 a Rr Z : (1 <= m)%nat -> (2 <= a)%N ->
  LL = stackN Tk1 ++ [] -> Forall (le 2) (map N.to_nat Tk1) ->
  matL ZL1 = stackN Tk2 ++ Lr2 ++ matL ZL2 -> Forall (le 2) (map N.to_nat Tk2) ->
  LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), LTok b m :: ZL1))
     (sdenL (((C, Lr2, S1, pushm S0 2 (retV Tk2 [])), TReg (b + m - 1) m :: map TRun (retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z), ZL2)) 0.
Proof.
  intros Hm Ha EL1 HF1 EM HF2.
  set (Tk := Tk1 ++ toksN b m ++ Tk2).
  assert (HF : Forall (le 2) (map N.to_nat Tk)).
  { unfold Tk. rewrite !map_app. apply Forall_app'; [exact HF1|]. apply Forall_app'; [apply toksN_ge2|exact HF2]. }
  assert (HT : Tk <> []).
  { unfold Tk. destruct m as [|m]; [lia|]. cbn [toksN]. destruct Tk1; discriminate. }
  eapply LB_eq; [| |apply (walk_gen Tk (Lr2 ++ matL ZL2) a (Rr ++ matI Z) HT HF Ha)].
  - rewrite sdenL_eq, denote_eq, EL1. cbn [matL]. rewrite EM. unfold Tk. rewrite !stackN_app, app_nil_r, !den_app.
    cbn [den]. rewrite !den_app. reflexivity.
  - rewrite sdenL_eq, denote_eq. cbn [matI]. rewrite matI_TRun, !den_app, retV_pushm_app, right_node_eq. reflexivity.
Qed.
Lemma LB_refl x : LB x x 0.
Proof. exists O. split; [lia|apply multistep_0]. Qed.
Lemma LB_same x y : y = x -> LB x y 0.
Proof. intros ->. apply LB_refl. Qed.
End lin3s14_lmove.

Module lin3s14_fb.
Import Individual62 ES_v3 lin3r_rules lin3b2_rle lin3b2_sim lin3b2_shift lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove List Arith Lia NArith
 Bool ListNotations.
Definition hasNZ (LL : list run) : bool := existsb (fun r => negb (N.eqb (snd r) 0)) LL.
Lemma pop_app LL X : hasNZ LL = true -> pop (LL ++ X) = (fst (pop LL), snd (pop LL) ++ X).
Proof.
  induction LL as [|[b n] L' IH]; intro H; [discriminate|].
  cbn [hasNZ existsb snd] in H. destruct n as [|p].
  - cbn [app pop]. apply IH. exact H.
  - destruct p; reflexivity.
Qed.
Lemma pop_hasNZ LL : hasNZ (snd (pop LL)) = true -> hasNZ LL = true.
Proof.
  induction LL as [|[b n] L' IH]; intro H; [exact H|]. destruct n as [|p].
  - cbn [pop] in H. cbn [hasNZ existsb snd negb N.eqb orb]. exact (IH H).
  - unfold hasNZ. cbn [existsb snd]. reflexivity.
Qed.
Lemma takeP_hasNZ P : forall LL, hasNZ (snd (takeP P LL)) = true -> hasNZ LL = true.
Proof.
  induction P as [|P IH]; intros LL H; [exact H|]. cbn [takeP] in H.
  destruct (pop LL) as [h LL'] eqn:E. destruct (takeP P LL') as [c LL''] eqn:E2. cbn [snd] in H.
  apply pop_hasNZ. rewrite E. cbn [snd]. apply IH. rewrite E2. exact H.
Qed.
Lemma takeP_app P : forall LL X, hasNZ (snd (takeP P LL)) = true ->
  takeP P (LL ++ X) = (fst (takeP P LL), snd (takeP P LL) ++ X).
Proof.
  induction P as [|P IH]; intros LL X H; [reflexivity|]. cbn [takeP] in *.
  pose proof (takeP_hasNZ (S P) LL) as HL. cbn [takeP] in HL.
  destruct (pop LL) as [h LL'] eqn:E. destruct (takeP P LL') as [c LL''] eqn:E2. cbn [snd fst] in *.
  rewrite (pop_app LL X (HL H)), E. cbn [fst snd].
  assert (H2 : hasNZ (snd (takeP P LL')) = true) by (rewrite E2; exact H).
  rewrite (IH LL' X H2), E2. reflexivity.
Qed.
Lemma hasNZ_ne LL : hasNZ LL = true -> LL <> [].
Proof. destruct LL; [discriminate|congruence]. Qed.
Lemma step1_appL q LL s RR X c' : hasNZ LL = true -> step1 (q, LL, s, RR) = Some c' ->
  step1 (q, LL ++ X, s, RR) = Some (appL c' X).
Proof.
  intros H E. unfold step1 in *. destruct (tm (q, s)) as [[[s' []] q']|]; [| |discriminate];
    injection E as <-; cbn [appL].
  - rewrite (pop_app LL X H). reflexivity.
  - rewrite (pushn_app s' 1 LL X (hasNZ_ne _ H)). reflexivity.
Qed.
Lemma macro_appL q LL s RR X c' k : hasNZ LL = true -> macro (q, LL, s, RR) = Some (c', k) ->
  macro (q, LL ++ X, s, RR) = Some (appL c' X, k).
Proof.
  intros HNZ H. assert (HS : forall c1, step1 (q, LL, s, RR) = Some c1 -> step1 (q, LL ++ X, s, RR) = Some (appL c1 X)) by (intros c1; apply step1_appL; exact HNZ).
  destruct LL as [|[b n] L']; [discriminate|]. cbn [app] in *. unfold macro in *.
  destruct q, b, n as [|p], s;
    try (match type of H with context [step1 ?c0] => revert H; destruct (step1 c0) as [c1|] eqn:E; intro H end;
         [injection H as <- <-; rewrite (HS _ eq_refl); reflexivity|discriminate]);
    injection H as <- <-; reflexivity.
Qed.
Lemma shift_appL q LL s RR X c' k : hasNZ (snd (takeP Pwin LL)) = true -> shift (q, LL, s, RR) = Some (c', k) ->
  shift (q, LL ++ X, s, RR) = Some (appL c' X, k).
Proof.
  intros HT H. unfold shift in *. rewrite (takeP_app Pwin LL X HT).
  destruct (takeP Pwin LL) as [p L'] eqn:ET. cbn [fst snd].
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end;
    try (injection H as <- <-; cbn [appL]; rewrite app_assoc; reflexivity).
Qed.
Definition m9fb0 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if hasNZ LL then
    if is_wc c then macro c else
    match (if hasNZ (snd (takeP Pwin LL)) then shift c else None) with
    | Some r => Some r
    | None => macro c
    end
  else None.
Theorem m9fb0_sound c c' k X : m9fb0 c = Some (c', k) -> LB (denote (appL c X)) (denote (appL c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold m9fb0. destruct (hasNZ LL) eqn:HN; [|discriminate].
  assert (HM : macro (q, LL, s, RR) = Some (c', k) -> LB (denote (appL (q, LL, s, RR) X)) (denote (appL c' X)) k).
  { intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appL]. exact (macro_appL _ _ _ _ X _ _ HN E). }
  destruct (is_wc (q, LL, s, RR)); [exact HM|].
  destruct (hasNZ (snd (takeP Pwin LL))) eqn:HT; [|exact HM].
  destruct (shift (q, LL, s, RR)) as [[c1 k1]|] eqn:E; [|exact HM].
  intro H. injection H as <- <-. exists (N.to_nat k1). split; [lia|]. apply shift_sound. cbn [appL].
  exact (shift_appL _ _ _ _ X _ _ HT E).
Qed.
Definition m9fbL (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) => match m9fb0 c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
  | _ => None
  end.
Theorem m9fbL_sound : LSound m9fbL.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [m9fbL].
  destruct (m9fb0 c) as [[c1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil. exact (m9fb0_sound _ _ _ _ E).
Qed.
End lin3s14_fb.

Module lin3s14_ffast.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_lm lin3s7_blk lin3s13_fdacc lin3s14_ltape lin3s14_fdesc.
Definition fbA (q p : nat) : N :=
  N.of_nat (q - p) + cellsW (blkN p (LpN p - (1 + N.of_nat (q - p)))).
Definition fbB (q p : nat) : N :=
  N.of_nat (q - p) + cellsW (blkN p (LpN p - (3 + N.of_nat (q - p)))).
Definition fbC (q p : nat) : N :=
  if snd (rnd (blkN p (LpN p - (2 + (N.of_nat (q - p) - 1))))) then 4 else 0.
Lemma freshB_eq q p : lin3s9_fresh.freshB q p = (N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + fbA q p - fbB q p + fbC q p)%N.
Proof. reflexivity. Qed.
Definition dB (q p : nat) : Z := (Z.of_N (fbA q p) - Z.of_N (fbB q p) + Z.of_N (fbC q p) - 6)%Z.
Lemma freshB_split q p : (N.log2 (fbB q p + 6) < N.of_nat (2 * q + 3))%N ->
  Z.of_N (lin3s9_fresh.freshB q p) = (2 ^ Z.of_nat (2 * q + 3) + dB q p)%Z /\ (0 < 2 ^ Z.of_nat (2 * q + 3) + dB q p)%Z.
Proof.
  intro H. apply N.log2_lt_pow2 in H; [|lia].
  rewrite freshB_eq, N.shiftl_1_l. unfold dB.
  assert (E : Z.of_N (2 ^ N.of_nat (2 * q + 3)) = (2 ^ Z.of_nat (2 * q + 3))%Z)
    by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  set (P := (2 ^ N.of_nat (2 * q + 3))%N) in *. set (Pz := (2 ^ Z.of_nat (2 * q + 3))%Z) in *.
  assert (H8 : (8 <= P)%N).
  { unfold P. replace (N.of_nat (2 * q + 3)) with (3 + N.of_nat (2 * q))%N by lia.
    rewrite N.pow_add_r. pose proof (N.pow_nonzero 2 (N.of_nat (2 * q)) ltac:(lia)). lia. }
  lia.
Qed.
Definition lvlD (q : nat) : option Z :=
  match lin3s9_fresh.findp 64 1 q with
  | Some p => if N.ltb (N.log2 (fbB q p + 6)) (N.of_nat (2 * q + 3)) then Some (dB q p) else None
  | None => None
  end.
Fixpoint freshD (fuel q : nat) : option Z :=
  if Nat.ltb q 2 then Some 0%Z else
  match fuel with
  | O => None
  | S f => match lvlD q, freshD f (q - 1) with Some d, Some Dz => Some (d + Dz)%Z | _, _ => None end
  end.
Fixpoint geoT (q : nat) : N :=
  match q with
  | O | S O => 0%N
  | S q' => (N.shiftl 1 (N.of_nat (2 * q + 3)) + geoT q')%N
  end.
Definition geoN (q : nat) : N := if Nat.ltb q 2 then 0%N else ((N.shiftl 1 (N.of_nat (2 * q + 5)) - 128) / 3)%N.
Lemma geoT_3 q : (2 <= q)%nat -> (3 * geoT q + 128 = N.shiftl 1 (N.of_nat (2 * q + 5)))%N.
Proof.
  induction q as [|q IH]; intro Hq; [lia|]. destruct q as [|q]; [lia|].
  destruct q as [|q].
  - reflexivity.
  - change (geoT (S (S (S q)))) with (N.shiftl 1 (N.of_nat (2 * S (S (S q)) + 3)) + geoT (S (S q)))%N.
    rewrite N.mul_add_distr_l. specialize (IH ltac:(lia)). rewrite <- N.add_assoc, IH, !N.shiftl_1_l.
    replace (N.of_nat (2 * S (S (S q)) + 5)) with (2 + N.of_nat (2 * S (S (S q)) + 3))%N by lia.
    replace (N.of_nat (2 * S (S q) + 5)) with (N.of_nat (2 * S (S (S q)) + 3)) by lia.
    rewrite N.pow_add_r. lia.
Qed.
Theorem geoN_eq q : geoN q = geoT q.
Proof.
  unfold geoN. destruct (Nat.ltb_spec q 2) as [Hq|Hq].
  - destruct q as [|[|q]]; [reflexivity|reflexivity|lia].
  - rewrite <- (geoT_3 q Hq). replace (3 * geoT q + 128 - 128)%N with (geoT q * 3)%N by lia.
    apply N.div_mul. lia.
Qed.
Lemma geoT_S q : (2 <= q)%nat -> geoT q = (N.shiftl 1 (N.of_nat (2 * q + 3)) + geoT (q - 1))%N.
Proof. intro Hq. destruct q as [|[|q]]; [lia|lia|]. cbn [geoT]. replace (S (S q) - 1)%nat with (S q) by lia. reflexivity. Qed.
Definition tailOK (T : tailT) : bool := (tail_eqb T tE || tail_eqb T t1)%bool.
Definition fresh (q : nat) : N := (2 * lin3e0_fastphi.LpF q - 2)%N.
Lemma flevelB10_fresh q T p : tailOK T = true -> lin3s9_fresh.findp 64 1 q = Some p ->
  flevelB10 q T (fresh q) = Some (lin3s9_fresh.freshB q p).
Proof.
  intros HT Hp. unfold flevelB10, tailOK in *. rewrite HT, Hp. unfold fresh. rewrite N.eqb_refl. reflexivity.
Qed.
Lemma geoT_small q : (q < 2)%nat -> geoT q = 0%N.
Proof. intro H. destruct q as [|[|q]]; [reflexivity|reflexivity|lia]. Qed.
Lemma lvlD_spec q d : lvlD q = Some d -> exists p, lin3s9_fresh.findp 64 1 q = Some p /\ d = dB q p /\
  Z.of_N (lin3s9_fresh.freshB q p) = (2 ^ Z.of_nat (2 * q + 3) + d)%Z /\ (0 < 2 ^ Z.of_nat (2 * q + 3) + d)%Z.
Proof.
  unfold lvlD. destruct (lin3s9_fresh.findp 64 1 q) as [p|] eqn:Ep; [|discriminate].
  destruct (N.ltb_spec (N.log2 (fbB q p + 6)) (N.of_nat (2 * q + 3))) as [Hl|]; [|discriminate].
  intro H. injection H as <-. exists p. destruct (freshB_split q p Hl) as [E1 E2]. auto.
Qed.
Lemma geoT_Sz q : (2 <= q)%nat -> Z.of_N (geoT q) = (2 ^ Z.of_nat (2 * q + 3) + Z.of_N (geoT (q - 1)))%Z.
Proof. intro Hq. rewrite (geoT_S q Hq), N2Z.inj_add, N.shiftl_1_l, N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem freshD_pos f : forall q Dz, freshD f q = Some Dz -> (0 <= Z.of_N (geoT q) + Dz)%Z.
Proof.
  induction f as [|f IH]; intros q Dz H; cbn [freshD] in H;
    (destruct (Nat.ltb_spec q 2) as [Hq|Hq]; [injection H as <-; rewrite geoT_small by exact Hq; lia|]); [discriminate|].
  destruct (lvlD q) as [d|] eqn:E1; [|discriminate]. destruct (freshD f (q - 1)) as [Dz'|] eqn:E2; [|discriminate].
  injection H as <-. destruct (lvlD_spec _ _ E1) as (p & _ & _ & _ & Hp). specialize (IH _ _ E2).
  rewrite (geoT_Sz q Hq). lia.
Qed.
Lemma freshD_small f q : (q < 2)%nat -> freshD f q = Some 0%Z.
Proof. intro H. destruct f; cbn [freshD]; replace (Nat.ltb q 2) with true by (symmetry; apply Nat.ltb_lt; exact H); reflexivity. Qed.
Theorem fresh_run f : forall q T G0 A Dz, tailOK T = true -> (2 <= q)%nat -> (q - 1 <= f)%nat ->
  freshD f q = Some Dz -> (A + Z.to_N (Z.of_N (geoT q) + Dz) <= G0)%N ->
  fdescS f q T (fresh q) 2 G0 A = (1%nat, fresh 1, 2%N, (A + Z.to_N (Z.of_N (geoT q) + Dz))%N).
Proof.
  induction f as [|f IH]; intros q T G0 A Dz HT Hq Hf HD HG; [lia|].
  cbn [freshD] in HD. replace (Nat.ltb q 2) with false in HD by (symmetry; apply Nat.ltb_ge; lia).
  destruct (lvlD q) as [d|] eqn:E1; [|discriminate]. destruct (freshD f (q - 1)) as [Dz'|] eqn:E2; [|discriminate].
  injection HD as <-. destruct (lvlD_spec _ _ E1) as (p & Ep & _ & Eb & Hb).
  pose proof (freshD_pos _ _ _ E2) as HR.
  set (b := lin3s9_fresh.freshB q p) in *.
  assert (ET : Z.to_N (Z.of_N (geoT q) + (d + Dz')) = (b + Z.to_N (Z.of_N (geoT (q - 1)) + Dz'))%N).
  { rewrite (geoT_Sz q Hq). lia. }
  rewrite ET in HG |- *.
  cbn [fdescS]. replace (Nat.leb 2 q) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite (flevelB10_fresh q T p HT Ep). fold b.
  replace (A + b <=? G0)%N with true by (symmetry; apply N.leb_le; lia).
  change (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N with (fresh (q - 1)).
  destruct (Nat.ltb_spec (q - 1) 2) as [Hq1|Hq1].
  - replace Dz' with 0%Z in * by (rewrite (freshD_small f (q - 1) Hq1) in E2; congruence).
    rewrite (geoT_small (q - 1)) by exact Hq1. change (Z.to_N (Z.of_N 0 + 0)) with 0%N. rewrite N.add_0_r.
    replace (q - 1)%nat with 1%nat by lia.
    destruct f as [|f]; reflexivity.
  - rewrite (IH (q - 1) T G0 (A + b)%N Dz' HT Hq1 ltac:(lia) E2 ltac:(lia)). rewrite N.add_assoc. reflexivity.
Qed.
Definition fastRest (f q : nat) (T : tailT) (G0 A : N) : option (nat * N * N * N) :=
  if (Nat.leb 2 q && Nat.leb (q - 1) f && tailOK T)%bool then
    match freshD f q with
    | Some Dz =>
      let tot := (A + Z.to_N (Z.of_N (geoN q) + Dz))%N in
      if (tot <=? G0)%N then Some (1%nat, fresh 1, 2%N, tot) else None
    | None => None
    end
  else None.
Theorem fastRest_spec f q T G0 A r : fastRest f q T G0 A = Some r -> fdescS f q T (fresh q) 2 G0 A = r.
Proof.
  unfold fastRest. destruct (Nat.leb_spec 2 q); [|discriminate]. destruct (Nat.leb_spec (q - 1) f); [|discriminate].
  destruct (tailOK T) eqn:HT; [|discriminate]. cbn [andb].
  destruct (freshD f q) as [Dz|] eqn:ED; [|discriminate]. rewrite geoN_eq.
  destruct (N.leb_spec (A + Z.to_N (Z.of_N (geoT q) + Dz)) G0) as [HG|]; [|discriminate].
  intro Hr. injection Hr as <-. apply fresh_run; assumption.
Qed.
End lin3s14_ffast.

Module lin3s14_rfdesc.
Import lin3t_round lin3b1_jump lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s13_fdacc lin3s14_ltape lin3s14_fdesc lin3s14_ffast
 lin3s14_lmove lin3r4_loc.
Definition len3 (v : lmv) : bool := match vR v with _ :: _ :: _ :: _ => true | _ => false end.
Lemma len3_tail v : len3 v = true -> exists r1 Rt, vR v = r1 :: Rt /\ Rt <> [].
Proof. unfold len3. destruct (vR v) as [|r1 [|r2 [|r3 Rt]]]; try discriminate. intros _. exists r1, (r2 :: r3 :: Rt). split; congruence. Qed.
Lemma fdesc_out12_vA_app v G Rt X c' k : Rt <> [] -> fdesc_out12_vA v G (Some Rt) = Some (c', k) ->
  fdesc_out12_vA (vapp v X) G (Some (Rt ++ X)) = Some (appR c' X, k).
Proof.
  intros HR H. unfold fdesc_out12_vA in *. cbn [vapp vdec vDg vphi vT vn vL0].
  destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (fdescA q q (vT v) s (vn v) G 0%N []) as [[[[q' s'] n'] A'] acc'].
  destruct (Nat.ltb q' q); [|discriminate]. injection H as <- <-.
  rewrite lm_out_app, pushn_app by exact HR. reflexivity.
Qed.
Theorem fdesc13_local : LocalV try_fdesc13_vA len3.
Proof.
  intros v c c2 c' k X Hg H. destruct (len3_tail v Hg) as (r1 & Rt & Ev & HR).
  unfold try_fdesc13_vA, try_fdescB_v, try_fdesc12_vA in *. cbn [vapp vT vR] in *. rewrite Ev in *. cbn [app].
  destruct (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct r1 as [[] G]; [|discriminate]. exact (fdesc_out12_vA_app v G Rt X c' k HR H).
Qed.
Lemma fdesc_outF_app v G Rt X c1 ZL : Rt <> [] -> fdesc_outS v G (Some Rt) = Some (c1, ZL) ->
  fdesc_outS (vapp v X) G (Some (Rt ++ X)) = Some (appR c1 X, ZL).
Proof.
  intros HR H. unfold fdesc_outS in *. cbn [vapp vdec vDg vphi vT vn vL0].
  destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool; [|discriminate].
  destruct (fdescS q q (vT v) s (vn v) G 0%N) as [[[q' s'] n'] A'].
  destruct (Nat.leb (q' + 3) q); [|discriminate]. injection H as <- <-.
  rewrite lm_out_app, pushn_app by exact HR. reflexivity.
Qed.
Theorem fdescF_rlocal v c c2 c1 ZL X : len3 v = true -> try_fdescS v c = Some (c1, ZL) ->
  try_fdescS (vapp v X) c2 = Some (appR c1 X, ZL).
Proof.
  intros Hg H. destruct (len3_tail v Hg) as (r1 & Rt & Ev & HR).
  unfold try_fdescS in *. cbn [vapp vT vR] in *. rewrite Ev in *. cbn [app].
  destruct (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool; [|discriminate].
  destruct r1 as [[] G]; [|discriminate]. exact (fdesc_outF_app v G Rt X c1 ZL HR H).
Qed.
Lemma appR_nil c : appR c [] = c.
Proof. destruct c as [[[q LL] s] RR]. cbn [appR]. rewrite app_nil_r. reflexivity. Qed.
Lemma appL_appR c X Y : appL (appR c Y) X = appR (appL c X) Y.
Proof. destruct c as [[[q LL] s] RR]. reflexivity. Qed.
Definition locB0 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  let '(lw, Lr) := takeW NRW LL in
  let '(rw, Rr) := takeW NRW RR in
  match Lr, Rr with
  | _ :: _, _ :: _ =>
    match lsearch LFUEL (q, lw, s, rw) 0 None with
    | Some (S n) =>
      match wsteps (S n) (q, lw, s, rw) with
      | Some (q', lw', s', rw') => Some ((q', pushL lw' Lr, s', pushL rw' Rr), N.of_nat (S n))
      | None => None
      end
    | _ => None
    end
  | _, _ => None
  end.
Theorem locB0_sound c c' k X Y : locB0 c = Some (c', k) ->
  LB (denote (appR (appL c X) Y)) (denote (appR (appL c' X) Y)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold locB0.
  destruct (takeW NRW LL) as [lw Lr] eqn:EL. destruct (takeW NRW RR) as [rw Rr] eqn:ER.
  destruct Lr as [|l0 Lr0]; [discriminate|]. destruct Rr as [|r0 Rr0]; [discriminate|].
  destruct (lsearch LFUEL (q, lw, s, rw) 0 None) as [[|n]|]; try discriminate.
  destruct (wsteps (S n) (q, lw, s, rw)) as [[[[q' lw'] s'] rw']|] eqn:Ew; [|discriminate].
  intro H. injection H as <- <-.
  pose proof (takeW_app _ _ _ _ X EL ltac:(discriminate)) as EL2.
  pose proof (takeW_app _ _ _ _ Y ER ltac:(discriminate)) as ER2.
  pose proof (wsteps_sound (den ((l0 :: Lr0) ++ X) 0inf) (den ((r0 :: Rr0) ++ Y) 0inf) _ _ _ Ew) as Hm.
  exists (S n). split; [lia|]. cbn [appL appR].
  destruct (pushL_app lw' (l0 :: Lr0) X ltac:(discriminate)) as [EP _].
  destruct (pushL_app rw' (r0 :: Rr0) Y ltac:(discriminate)) as [EQ _].
  rewrite !denote_eq, <- EP, <- EQ, !pushL_den, (takeW_den _ _ _ _ EL2), (takeW_den _ _ _ _ ER2). exact Hm.
Qed.
Definition locB (x : lscfg) : option (lscfg * N) :=
  match x with ((c, Z), ZL) => match locB0 c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end end.
Theorem locB_sound : LSound locB.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [locB]. destruct (locB0 c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-. cbn [sdenL]. unfold sden. exact (locB0_sound _ _ _ _ _ E).
Qed.
End lin3s14_rfdesc.

Module lin3s14_rmac2.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3b2_walk lin3b2_shift
 lin3e0_sim7 lin3s10_core lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_fb List Arith Lia NArith ZArith Bool ListNotations.
Fixpoint rlen (n : nat) (R : list run) : bool :=
  match n with O => true | S n' => match R with [] => false | _ :: R' => rlen n' R' end end.
Definition appRk (X : list run) (r : rcfg * N) : rcfg * N := (appR (fst r) X, snd r).
Lemma rlen2 R : rlen 2 R = true -> exists r1 r2 R', R = r1 :: r2 :: R'.
Proof. destruct R as [|r1 [|r2 R']]; cbn; try discriminate. intros _. eauto. Qed.
Lemma pushn_ne b n R : R <> [] -> pushn b n R <> [].
Proof.
  intro H. destruct n as [|p]; [exact H|]. destruct R as [|[b' k] R]; [congruence|]. cbn.
  destruct (sym_eqb b b'); discriminate.
Qed.
Lemma rest_take_eq R u X : rlen 2 R = true ->
  rest_take (R ++ X) u = option_map (fun R3 => R3 ++ X) (rest_take R u).
Proof.
  intro H. destruct (rlen2 R H) as (r1 & r2 & R' & ->). destruct r1 as [[] g]; cbn [app rest_take].
  - destruct (u <=? g)%N; [|reflexivity]. cbn [option_map]. f_equal.
    change (r2 :: R' ++ X) with ((r2 :: R') ++ X). apply pushn_app. discriminate.
  - destruct (u =? 0)%N; reflexivity.
Qed.
Lemma avail_app R X : rlen 2 R = true -> avail (R ++ X) = avail R.
Proof. intro H. destruct (rlen2 R H) as (r1 & r2 & R' & ->). destruct r1 as [[] g]; reflexivity. Qed.
Lemma choose8_app Fm s cs R X : rlen 2 R = true -> lin3e1b_sim8.choose8 Fm s cs (R ++ X) = lin3e1b_sim8.choose8 Fm s cs R.
Proof. intro H. unfold lin3e1b_sim8.choose8. rewrite (avail_app R X H). reflexivity. Qed.
Lemma room_ok_app R X : rlen 2 R = true -> room_ok (R ++ X) = room_ok R.
Proof. intro H. unfold room_ok. rewrite (avail_app R X H). reflexivity. Qed.
Lemma lm_out_appR L0 n Xw T R2 Y : lm_out L0 n Xw T (R2 ++ Y) = appR (lm_out L0 n Xw T R2) Y.
Proof. rewrite lm_out_app. reflexivity. Qed.
Lemma jump9_appR v X : rlen 2 (vR v) = true -> try_jump9_v (vapp v X) = option_map (appRk X) (try_jump9_v v).
Proof.
  intro H. unfold try_jump9_v, vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  rewrite (room_ok_app _ X H). destruct (room_ok (vR v)); [|reflexivity].
  destruct (vdec v) as [[Fm s]|]; [|reflexivity]. cbv zeta.
  repeat (match goal with |- context [if ?b then _ else _] =>
            lazymatch b with context [vR v] => fail | _ => destruct b; [|reflexivity] end end).
  rewrite (choose8_app _ _ _ _ X H).
  destruct (lin3e1b_sim8.choose8 _ _ _ (vR v)) as [[[k PSk] u]|]; [|reflexivity].
  destruct (k <=? s)%N; [|reflexivity].
  rewrite (rest_take_eq _ u X H). destruct (rest_take (vR v) u) as [R2|]; [|reflexivity].
  cbn [option_map appRk fst snd]. rewrite lm_out_appR. reflexivity.
Qed.
Lemma round_appR n L0 Xw T R Y : rlen 2 R = true ->
  try_round n L0 Xw T (R ++ Y) = option_map (appRk Y) (try_round n L0 Xw T R).
Proof.
  intro H. unfold try_round. destruct (roundT Xw T) as [[[Yw T'] c]|]; [|reflexivity].
  rewrite (rest_take_eq _ _ Y H). destruct (rest_take R _); [|reflexivity].
  cbn [option_map appRk fst snd]. rewrite lm_out_appR. reflexivity.
Qed.
Lemma normpush_app x L Y : L <> [] -> normpush x (L ++ Y) = normpush x L ++ Y /\ normpush x L <> [].
Proof.
  intro H. destruct x as [b n]. destruct L as [|[b' m] L']; [congruence|]. unfold normpush. cbn [app].
  destruct (n =? 0)%N; [split; [reflexivity|exact H]|].
  destruct (sym_eqb b b'); split; try reflexivity; discriminate.
Qed.
Lemma normpush_hasNZ x L : hasNZ L = true -> hasNZ (normpush x L) = true.
Proof.
  intro H. destruct x as [b n]. unfold normpush. destruct (N.eqb_spec n 0) as [Hn|Hn]; [exact H|].
  destruct L as [|[b' m] L']; [unfold hasNZ; cbn; destruct (N.eqb_spec n 0); [lia|reflexivity]|].
  destruct (sym_eqb b b'); unfold hasNZ; cbn [existsb snd];
    [destruct (N.eqb_spec (n + m) 0); [lia|reflexivity]|destruct (N.eqb_spec n 0); [lia|reflexivity]].
Qed.
Lemma napp_app A L Y : L <> [] -> napp A (L ++ Y) = napp A L ++ Y /\ napp A L <> [].
Proof.
  intro H. induction A as [|x A IH]; [split; [reflexivity|exact H]|].
  cbn [napp fold_right]. fold (napp A (L ++ Y)). fold (napp A L).
  destruct IH as [E HN]. rewrite E. exact (normpush_app x _ Y HN).
Qed.
Lemma napp_hasNZ A L : hasNZ L = true -> hasNZ (napp A L) = true.
Proof.
  intro H. induction A as [|x A IH]; [exact H|]. cbn [napp fold_right]. fold (napp A L).
  apply normpush_hasNZ, IH.
Qed.
Lemma hasNZ_ne' L : hasNZ L = true -> L <> [].
Proof. destruct L; [discriminate|congruence]. Qed.
Lemma sweep_appR n L0 Xw T R Y : hasNZ R = true ->
  lin3e1b_sim8.try_sweep n L0 Xw T (R ++ Y) = option_map (appRk Y) (lin3e1b_sim8.try_sweep n L0 Xw T R).
Proof.
  intro H. unfold lin3e1b_sim8.try_sweep. destruct Xw as [|[] [|[] W]]; try reflexivity.
  destruct (sweepE [3] W) as [K1 W1|K|]; try reflexivity.
  cbn [option_map appRk fst snd]. unfold lin3e1b_sim8.sweep_out. cbv zeta.
  destruct (napp_app (rle_cells (tc T)) R Y (hasNZ_ne' _ H)) as [E _]. rewrite E.
  rewrite (pop_app _ Y (napp_hasNZ (rle_cells (tc T)) R H)). reflexivity.
Qed.
Definition atG (v : lmv) : bool := (rlen 2 (vR v) && hasNZ (vR v))%bool.
Theorem at_lm9_appR v c c2 X : atG v = true -> at_lm9_v (vapp v X) c2 = option_map (appRk X) (at_lm9_v v c).
Proof.
  intro HG. unfold atG in HG. apply andb_prop in HG as [H1 H2].
  unfold at_lm9_v. rewrite (jump9_appR v X H1). destruct (try_jump9_v v); [reflexivity|]. cbn [option_map].
  unfold vapp at 1 2 3 4 5. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  rewrite (round_appR _ _ _ _ _ X H1). destruct (try_round _ _ _ _ _); [reflexivity|]. cbn [option_map].
  unfold vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. apply sweep_appR, H2.
Qed.
Lemma walk_move_appR q LL s RR X : rlen 2 RR = true ->
  walk_move (q, LL, s, RR ++ X) = option_map (appRk X) (walk_move (q, LL, s, RR)).
Proof.
  intro H. destruct (rlen2 RR H) as (r1 & r2 & R' & ->).
  destruct q, s; try reflexivity. destruct r1 as [[] a]; try reflexivity. cbn [app walk_move].
  destruct (2 <=? a)%N; [|reflexivity].
  destruct (parse_stack LL) as [|t K]; [reflexivity|].
  destruct (strip (stack_runs (t :: K)) LL) as [Lrest|]; [|reflexivity].
  destruct (lin3w_wipe.walk2 (t :: K) [Tp]) as [K' W'].
  cbn [option_map appRk fst snd appR]. f_equal. f_equal. f_equal.
  change (r2 :: R' ++ X) with ((r2 :: R') ++ X).
  rewrite (pushn_app S0 (a - 2) (r2 :: R') X) by discriminate.
  destruct (napp_app (rle_cells (S0 :: flat W')) (pushn S0 (a - 2) (r2 :: R')) X) as [E _];
    [apply pushn_ne; discriminate|]. rewrite E. reflexivity.
Qed.
Lemma step1_appR q LL s RR X : hasNZ RR = true ->
  step1 (q, LL, s, RR ++ X) = option_map (fun c => appR c X) (step1 (q, LL, s, RR)).
Proof.
  intro H. unfold step1. destruct (tm (q, s)) as [[[s' []] q']|]; cbn [option_map appR]; [| |reflexivity].
  - rewrite (pushn_app s' 1 RR X (hasNZ_ne' _ H)). reflexivity.
  - rewrite (pop_app RR X H). reflexivity.
Qed.
Lemma macro_appR q LL s RR X : hasNZ RR = true ->
  macro (q, LL, s, RR ++ X) = option_map (appRk X) (macro (q, LL, s, RR)).
Proof.
  intro H. pose proof (hasNZ_ne' _ H) as HN. unfold macro.
  assert (HS : match step1 (q, LL, s, RR ++ X) with Some c' => Some (c', 1%N) | None => None end =
               option_map (appRk X) (match step1 (q, LL, s, RR) with Some c' => Some (c', 1%N) | None => None end)).
  { rewrite (step1_appR q LL s RR X H). destruct (step1 (q, LL, s, RR)); reflexivity. }
  destruct q, s; try exact HS; destruct LL as [|[[] [|p]] L']; try exact HS; cbn [option_map appRk fst snd appR];
    rewrite (pushn_app _ _ RR X HN); reflexivity.
Qed.
Fixpoint cpStop (b1 : Sym) (n1 : N) (b2 : Sym) (n2 : N) (R : list run) : bool :=
  match R with
  | (x1, m1) :: (x2, m2) :: R' =>
    if (sym_eqb x1 b1 && N.eqb m1 n1 && sym_eqb x2 b2 && N.eqb m2 n2)%bool then cpStop b1 n1 b2 n2 R' else true
  | _ => false
  end.
Lemma count_pairs_app b1 n1 b2 n2 R X : cpStop b1 n1 b2 n2 R = true ->
  count_pairs b1 n1 b2 n2 (R ++ X) = count_pairs b1 n1 b2 n2 R.
Proof.
  revert R. fix IH 1. intros R H. destruct R as [|[x1 m1] [|[x2 m2] R']]; try discriminate.
  cbn [cpStop] in H. cbn [app count_pairs].
  destruct (sym_eqb x1 b1), (N.eqb m1 n1), (sym_eqb x2 b2), (N.eqb m2 n2); cbn [andb] in H; try reflexivity.
  rewrite (IH R' H). reflexivity.
Qed.
Lemma first_block_app s RR X : rlen 2 RR = true ->
  first_block s (RR ++ X) = match first_block s RR with Some (a, b, cc, R2) => Some (a, b, cc, R2 ++ X) | None => None end.
Proof.
  intro H. destruct (rlen2 RR H) as (r1 & [b2 n2] & R' & ->). destruct r1 as [b1 n1]. cbn [app first_block].
  destruct (sym_eqb b1 s); reflexivity.
Qed.
Lemma strip_long A : forall R X, rlen (length A) R = true -> strip A R = None -> strip A (R ++ X) = None.
Proof.
  induction A as [|[b n] A IH]; intros R X HL H; [discriminate|].
  destruct R as [|[b' n'] R]; [discriminate|]. cbn [length rlen] in HL. cbn [app strip] in *.
  destruct (sym_eqb b b' && N.eqb n n')%bool; [|reflexivity]. exact (IH R X HL H).
Qed.
Definition shiftOK (c : rcfg) : bool :=
  let '(q, LL, s, RR) := c in
  (rlen 2 RR &&
  match first_block s RR with
  | Some (a, b, cc, R2) =>
    cpStop s a b cc R2 &&
    match cells_of s a ++ cells_of b cc with
    | [] => true
    | u0 :: urest =>
      match strip (rle_cells (urest ++ wpow (cells_of s a ++ cells_of b cc) (count_pairs s a b cc R2))) RR with
      | Some R'' => hasNZ R''
      | None => rlen (length (rle_cells (urest ++ wpow (cells_of s a ++ cells_of b cc) (count_pairs s a b cc R2)))) RR
      end
    end
  | None => true
  end)%bool.
Lemma shift_appR q LL s RR X : shiftOK (q, LL, s, RR) = true ->
  lin3b2_shift.shift (q, LL, s, RR ++ X) = option_map (appRk X) (lin3b2_shift.shift (q, LL, s, RR)).
Proof.
  intro H. cbn [shiftOK] in H. apply andb_prop in H as [H2 H]. unfold lin3b2_shift.shift.
  rewrite (first_block_app s RR X H2).
  destruct (first_block s RR) as [[[[a b] cc] R2]|]; [|reflexivity].
  apply andb_prop in H as [HC H]. rewrite (count_pairs_app _ _ _ _ _ X HC).
  destruct (sym_eqb b s); [reflexivity|]. destruct (64 <? a)%N; [reflexivity|]. destruct (64 <? cc)%N; [reflexivity|].
  destruct (count_pairs s a b cc R2 <? 2)%nat; [reflexivity|]. cbv zeta.
  revert H. generalize (cells_of s a ++ cells_of b cc) as U. intros U H.
  destruct U as [|u0 urest]; [reflexivity|].
  destruct (negb (sym_eqb u0 s)); [reflexivity|].
  destruct (takeP Pwin LL) as [p L'].
  destruct (lsim kmax q p u0 urest) as [[[q' Fw] k]|]; [|reflexivity].
  destruct (q_eqb q q'); [|reflexivity].
  destruct (list_eq_dec eqb_sym (firstn Pwin Fw) p); [|reflexivity].
  destruct (strip _ RR) as [R''|] eqn:ES.
  - rewrite (strip_app _ _ _ X ES). rewrite (pop_app R'' X H). reflexivity.
  - rewrite (strip_long _ RR X H ES). reflexivity.
Qed.
Definition m9X (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if atG v then
    match at_lm9_v v c with
    | Some r => Some r
    | None =>
      let '(_, _, _, RR) := c in
      if (rlen 2 RR && hasNZ RR)%bool then
        match walk_move c with
        | Some r => Some r
        | None => if is_wc c then macro c else
                  if shiftOK c then match lin3b2_shift.shift c with Some r => Some r | None => macro c end else None
        end
      else None
    end
  else None.
Theorem m9X_spec v c c' k X : m9X v c = Some (c', k) ->
  move9_v v c = Some (c', k) /\ move9_v (vapp v X) (appR c X) = Some (appR c' X, k).
Proof.
  unfold m9X, move9_v. destruct (atG v) eqn:HG; [|discriminate].
  rewrite (at_lm9_appR v c (appR c X) X HG).
  destruct (at_lm9_v v c) as [r|]; [intro H; injection H as ->; split; reflexivity|]. cbn [option_map].
  destruct c as [[[q LL] s] RR]. cbn [appR].
  destruct (rlen 2 RR && hasNZ RR)%bool eqn:HR; [|discriminate]. apply andb_prop in HR as [HR1 HR2].
  rewrite (walk_move_appR q LL s RR X HR1).
  destruct (walk_move (q, LL, s, RR)) as [r|]; [intro H; injection H as ->; split; reflexivity|]. cbn [option_map].
  assert (Ewc : lin3b2_shift.is_wc (q, LL, s, RR ++ X) = lin3b2_shift.is_wc (q, LL, s, RR)) by reflexivity.
  rewrite Ewc. destruct (lin3b2_shift.is_wc (q, LL, s, RR)).
  - intro H. split; [exact H|]. rewrite (macro_appR q LL s RR X HR2), H. reflexivity.
  - destruct (shiftOK (q, LL, s, RR)) eqn:HS; [|discriminate].
    rewrite (shift_appR q LL s RR X HS).
    destruct (lin3b2_shift.shift (q, LL, s, RR)) as [r|]; [intro H; injection H as ->; split; reflexivity|]. cbn [option_map].
    intro H. split; [exact H|]. rewrite (macro_appR q LL s RR X HR2), H. reflexivity.
Qed.
Lemma bcovf_v_appR v c c2 X : rlen 2 (vR v) = true ->
  try_bcovf_v (vapp v X) c2 = option_map (appRk X) (try_bcovf_v v c).
Proof.
  intro H. destruct (rlen2 _ H) as (r1 & r2 & R' & ER).
  unfold try_bcovf_v, vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. rewrite ER.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. cbn [app lin3m3_ovf.blankfix].
  destruct r1 as [[] G0]; [|reflexivity]. destruct (usedOvC Pb rho <=? G0)%N; [|reflexivity].
  cbn [option_map appRk fst snd appR]. change (r2 :: R' ++ X) with ((r2 :: R') ++ X).
  rewrite (pushn_app S0 _ (r2 :: R') X) by discriminate. rewrite app_comm_cons, app_assoc. reflexivity.
Qed.
Lemma strip_long_eq A : forall R X k, rlen (length A + k) R = true ->
  strip A (R ++ X) = option_map (fun R' => R' ++ X) (strip A R) /\ (forall R', strip A R = Some R' -> rlen k R' = true).
Proof.
  induction A as [|[b n] A IH]; intros R X k HL.
  - split; [reflexivity|]. intros R' E. injection E as <-. exact HL.
  - destruct R as [|[b' n'] R]; [discriminate|]. cbn [length rlen Nat.add] in HL. cbn [app strip].
    destruct (sym_eqb b b' && N.eqb n n')%bool; [|split; [reflexivity|discriminate]]. exact (IH R X k HL).
Qed.
Fixpoint stripMis (A R : list run) : bool :=
  match A, R with
  | [], _ => false
  | (b, n) :: A', (b', n') :: R' => if (sym_eqb b b' && N.eqb n n')%bool then stripMis A' R' else true
  | _ :: _, [] => false
  end.
Lemma strip_mis_app A : forall R X, stripMis A R = true -> strip A R = None /\ strip A (R ++ X) = None.
Proof.
  induction A as [|[b n] A IH]; intros R X H; [discriminate|].
  destruct R as [|[b' n'] R]; [discriminate|]. cbn [stripMis] in H. cbn [app strip].
  destruct (sym_eqb b b' && N.eqb n n')%bool; [exact (IH R X H)|split; reflexivity].
Qed.
Definition childG (v : lmv) : bool :=
  match vR v with
  | [] => false
  | _ :: R1 => match vdec v with
               | Some (FE Pb _, _) =>
                 (rlen (length (rle_cells (WOvC Pb)) + 2) R1 || stripMis (rle_cells (WOvC Pb)) R1)%bool
               | _ => true
               end
  end.
Lemma child10F_v_appR fs fu fc v c c2 X : childG v = true ->
  try_child10F_v fs fu fc (vapp v X) c2 = option_map (appRk X) (try_child10F_v fs fu fc v c).
Proof.
  intro HG. unfold childG in HG. unfold try_child10F_v, vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vR v) as [|r1 R1]; [discriminate|].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. cbn [app]. destruct r1 as [[] gbc]; [|reflexivity].
  apply orb_prop in HG as [HG|HM];
    [|destruct (strip_mis_app _ _ X HM) as [M1 M2]; rewrite M1, M2; reflexivity].
  destruct (strip_long_eq (rle_cells (WOvC Pb)) R1 X 2 HG) as [E1 E2]. rewrite E1.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [R''|] eqn:ES; [|reflexivity].
  specialize (E2 _ eq_refl). destruct (rlen2 _ E2) as (x1 & x2 & R3 & ->). cbn [option_map app].
  destruct x1 as [[] Gr]; [|reflexivity].
  destruct (lin3s9_child.childRun9 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool; [|reflexivity]. cbn [option_map appRk fst snd].
  change (x2 :: R3 ++ X) with ((x2 :: R3) ++ X). rewrite (pushn_app S0 _ (x2 :: R3) X) by discriminate.
  rewrite lm_out_appR. reflexivity.
Qed.
Definition child2_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (lin3e1b_fastphi2.phiENW2 Pb rho) &&
        Nat.leb 3 Pb)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvC Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match lin3s5_child.childRun2 lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3d25_window.UoN (Pb - 1) + lin3m2_rcfg.KdF (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (lm_out (vL0 v) (inc + vn v) (enc (phiON P' s')) t1
                    (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma child2_v_eq c v : mklmv c = Some v -> child2_v v c = lin3s5_child.try_child2 c.
Proof.
  intro H. lmopen H. unfold child2_v, lin3s5_child.try_child2, lin3s5_child.try_child2F. lmred. lmrw.
  destruct (decodeW Dg T) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity. rewrite WOvC_eq. reflexivity.
Qed.
Lemma child2_v_appR v c c2 X : childG v = true -> child2_v (vapp v X) c2 = option_map (appRk X) (child2_v v c).
Proof.
  intro HG. unfold childG in HG. unfold child2_v, vapp. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vR v) as [|r1 R1]; [discriminate|].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. cbn [app]. destruct r1 as [[] gbc]; [|reflexivity].
  apply orb_prop in HG as [HG|HM];
    [|destruct (strip_mis_app _ _ X HM) as [M1 M2]; rewrite M1, M2; reflexivity].
  destruct (strip_long_eq (rle_cells (WOvC Pb)) R1 X 2 HG) as [E1 E2]. rewrite E1.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [R''|] eqn:ES; [|reflexivity].
  specialize (E2 _ eq_refl). destruct (rlen2 _ E2) as (x1 & x2 & R3 & ->). cbn [option_map app].
  destruct x1 as [[] Gr]; [|reflexivity].
  destruct (lin3s5_child.childRun2 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool; [|reflexivity]. cbn [option_map appRk fst snd].
  change (x2 :: R3 ++ X) with ((x2 :: R3) ++ X). rewrite (pushn_app S0 _ (x2 :: R3) X) by discriminate.
  rewrite lm_out_appR. reflexivity.
Qed.
Lemma post_appR c v X : mklmvS c = Some v -> rlen 2 (vR v) = true -> childG v = true ->
  lin3s5_resume.orM lin3m3_ovf.try_bcovf (lin3s5_resume.orM lin3s9_child.try_child10 lin3s5_child.try_child2) (appR c X) =
  option_map (appRk X)
    (lin3s5_resume.orM lin3m3_ovf.try_bcovf (lin3s5_resume.orM lin3s9_child.try_child10 lin3s5_child.try_child2) c).
Proof.
  intros E H2 HG. destruct (mklmvS_spec _ _ E) as [Hm HX]. specialize (HX X).
  unfold lin3s5_resume.orM, lin3s9_child.try_child10.
  rewrite <- (try_bcovf_v_eq _ _ HX), <- (try_bcovf_v_eq _ _ Hm), (bcovf_v_appR v c _ X H2).
  destruct (try_bcovf_v v c) as [r|]; [reflexivity|]. cbn [option_map].
  rewrite <- (try_child10F_v_eq _ _ _ _ _ HX), <- (try_child10F_v_eq _ _ _ _ _ Hm), (child10F_v_appR _ _ _ v c _ X HG).
  destruct (try_child10F_v _ _ _ v c) as [r|]; [reflexivity|]. cbn [option_map].
  rewrite <- (child2_v_eq _ _ HX), <- (child2_v_eq _ _ Hm). apply (child2_v_appR v c _ X HG).
Qed.
Definition res13X (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if resumeGuard_v v then
    match m9X v c with
    | Some (c1, k1) =>
      match mklmvS c1 with
      | Some v1 =>
        if (rlen 2 (vR v1) && childG v1)%bool then
          match lin3s5_resume.orM lin3m3_ovf.try_bcovf
                  (lin3s5_resume.orM lin3s9_child.try_child10 lin3s5_child.try_child2) c1 with
          | Some (c2, k2) => Some (c2, (k1 + k2)%N)
          | None => None
          end
        else None
      | None => None
      end
    | None => None
    end
  else None.
Theorem res13X_spec v c c' k X : res13X v c = Some (c', k) ->
  lin3s13_resume.try_resume13 (vapp v X) (appR c X) = Some (appR c' X, k).
Proof.
  unfold res13X, lin3s13_resume.try_resume13.
  replace (resumeGuard_v (vapp v X)) with (resumeGuard_v v) by reflexivity.
  destruct (resumeGuard_v v); [|discriminate].
  destruct (m9X v c) as [[c1 k1]|] eqn:E1; [|discriminate].
  destruct (m9X_spec v c c1 k1 X E1) as [_ M]. unfold lin3s5_resume.seqM. rewrite M.
  destruct (mklmvS c1) as [v1|] eqn:E2; [|discriminate].
  destruct (rlen 2 (vR v1) && childG v1)%bool eqn:HG; [|discriminate]. apply andb_prop in HG as [H2 HC].
  rewrite (post_appR c1 v1 X E2 H2 HC).
  destruct (lin3s5_resume.orM _ _ c1) as [[c2 k2]|]; [|discriminate].
  intro H. injection H as <- <-. reflexivity.
Qed.
Definition try_resume13_s : smac := fun sc => let '(c, Z) := sc in
  match mklmvS c with
  | Some v => match res13X v c with Some (c', k) => Some ((c', Z), k) | None => None end
  | None => None
  end.
Theorem try_resume13_s_sound : SMSound try_resume13_s.
Proof.
  intros [c Z] [c' Z'] k. cbn [try_resume13_s].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (res13X v c) as [[c1 k1]|] eqn:Em; [|discriminate]. intro H. injection H as <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  exact (lin3s13_resume.try_resume13_sound _ _ _ _ (HX (matI Z)) (res13X_spec v c c1 k1 (matI Z) Em)).
Qed.
Theorem child10_local : LocalV (try_child10F_v lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Proof.
  intros v c c2 c' k X HG H. rewrite (child10F_v_appR _ _ _ v c c2 X HG), H. reflexivity.
Qed.
End lin3s14_rmac2.

Module lin3s14_sim.
Import lin3b2_rle lin3b2_sim lin3s10_lm lin3s11_tape lin3s14_ltape lin3s14_fdesc lin3s14_ffast lin3s14_lmove lin3s14_fb.
Lemma sdenL_nil' sc : sdenL (sc, []) = sden sc.
Proof. destruct sc as [c Z]. apply sdenL_nil. Qed.
Definition fdescL (sc : scfg) : option (lscfg * N) :=
  match sc with
  | (c, []) => match mklmv c with
               | Some v => match try_fdescS v c with Some (c1, ZL1) => Some (((c1, []), ZL1), 0%N) | None => None end
               | None => None
               end
  | _ => None
  end.
Lemma fdescL_sound sc y k : fdescL sc = Some (y, k) -> LB (sdenL (sc, [])) (sdenL y) k.
Proof.
  destruct sc as [c [|z Z]]; cbn [fdescL]; [|discriminate].
  destruct (mklmv c) as [v|] eqn:Hv; [|discriminate].
  destruct (try_fdescS v c) as [[c1 ZL1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <-. rewrite sdenL_nil', sden_nil. exact (try_fdescS_sound _ _ _ _ Hv E).
Qed.
End lin3s14_sim.

Module lin3s15_child.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s7_cells lin3s7_child lin3s8_bor
 lin3m3_child lin3s14_ltape lin3s14_lmove.
Local Open Scope N_scope.
Definition gC (j : nat) : N := N.shiftl 1 (N.of_nat (2 * j + 3)) - 2.
Lemma gapsC_S j : lin3s9_child.gapsC (S j) = gC (S j) :: lin3s9_child.gapsC j.
Proof.
  rewrite !lin3s9_child.gapsC_eq. unfold lin3d31_child.gapsN.
  rewrite seq_S, rev_app_distr. cbn [rev app map]. unfold gC.
  rewrite lin3s9_fresh.shiftl_LpN. replace (1 + j)%nat with (S j) by lia. f_equal. lia.
Qed.
Fixpoint chainG (fu fc : nat) (j : nat) (P : nat) (s G : N) (f : option fstate) (acc : N) {struct j}
  : option ((nat * N * nat) * N) :=
  match j with
  | O => lin3s9_child.chainF8A fu fc P s G f [6] acc
  | S j' =>
    let H := gC (S j') in
    match fastOf8 P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) =>
      chainG fu fc j' (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) (acc + 3 * k1)
    | None =>
      match slowStep fu fc P s G H with
      | Some (st, G') =>
        let '(_, _, _, P2, s2) := st in chainG fu fc j' P2 s2 G' (anaS P2 s2) (acc + stepIncN st)
      | None => None
      end
    end
  end.
Theorem chainG_eq fu fc j : forall P s G f acc,
  chainG fu fc j P s G f acc = lin3s9_child.chainF8A fu fc P s G f (lin3s9_child.gapsC j ++ [6]) acc.
Proof.
  induction j as [|j IH]; intros P s G f acc; [reflexivity|].
  rewrite gapsC_S. cbn [chainG app lin3s9_child.chainF8A].
  destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|]; [apply IH|].
  destruct (slowStep fu fc P s G (gC (S j))) as [[st G']|]; [|reflexivity].
  destruct st as [[[[k1 gc] k2] P2] s2]. apply IH.
Qed.
Local Close Scope N_scope.
Lemma lm_out_appL L0 n Xw T R2 Y : lm_out (L0 ++ Y) n Xw T R2 = appL (lm_out L0 n Xw T R2) Y.
Proof. reflexivity. Qed.
Theorem child10_appL fs fu fc v c c2 X :
  try_child10F_v fs fu fc (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_child10F_v fs fu fc v c).
Proof.
  unfold try_child10F_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  destruct (lin3s9_child.childRun9 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool; reflexivity.
Qed.
End lin3s15_child.

Module lin3s15_lift.
Import Individual62 ES_v3 lin3b2_rle lin3b2_sim lin3b2_shift lin3s4_sim lin3s10_lm lin3s11_tape lin3s11_frame lin3s13_fdacc lin3s14_ltape
 lin3s14_fdesc lin3s14_ffast lin3s14_lmove lin3s14_fb lin3s14_rfdesc lin3s14_rmac2 lin3s15_child List Arith Lia NArith Bool ListNotations.
Definition LocalLV (g : lmv -> rcfg -> option (rcfg * N)) : Prop :=
  forall v c c2 X, g (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (g v c).
Definition liftLR (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => if guard v then match g v c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end else None
      | None => None
      end
    else None
  end.
Theorem liftLR_sound g guard (m : mac) : MSound m -> (forall c v, mklmv c = Some v -> g v c = m c) ->
  LocalV g guard -> LocalLV g -> LSound (liftLR g guard).
Proof.
  intros Hm Heq HR HL [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [liftLR].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:E; [|discriminate].
  destruct (guard v) eqn:Eg; [|discriminate].
  destruct (g v (q, LL, s, RR)) as [[c1 k1]|] eqn:Ev; [|discriminate].
  intro H. injection H as <- <- <- <-.
  destruct (mklmvS_spec _ _ E) as [_ HX].
  pose proof (HR v _ (appR (q, LL, s, RR) (matI Z)) c1 k1 (matI Z) Eg Ev) as E1.
  pose proof (HL (vapp v (matI Z)) (appR (q, LL, s, RR) (matI Z)) (appL (appR (q, LL, s, RR) (matI Z)) (matL ZL))
                 (matL ZL)) as E2.
  rewrite E1 in E2. cbn [option_map appLk fst snd] in E2.
  pose proof (mklmv_appL q LL s (RR ++ matI Z) (vapp v (matI Z)) (matL ZL) (HX (matI Z)) H2) as E3.
  rewrite (Heq (appL (appR (q, LL, s, RR) (matI Z)) (matL ZL)) _ E3) in E2.
  pose proof (Hm _ _ _ E2) as R.
  cbn [sdenL]. unfold sden. rewrite <- !appL_appR. exact R.
Qed.
Definition m9LR : lsmac := liftLR at_lm9_v atG.
Theorem m9LR_sound : LSound m9LR.
Proof.
  apply (liftLR_sound _ _ lin3e1b_sim9.at_lm9).
  - exact lin3e1b_sim9.at_lm9_sound.
  - intros c v H. exact (at_lm9_v_eq c v H).
  - intros v c c2 c' k X Hg H. rewrite (at_lm9_appR v c c2 X Hg), H. reflexivity.
  - intros v c c2 X. apply at_lm9_appL.
Qed.
Definition fb2 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if (hasNZ LL && rlen 2 RR && hasNZ RR)%bool then
    if is_wc c then macro c else
    match (if (hasNZ (snd (takeP Pwin LL)) && shiftOK c)%bool then shift c else None) with
    | Some r => Some r
    | None => macro c
    end
  else None.
Theorem fb2_sound c c' k X Y : fb2 c = Some (c', k) ->
  LB (denote (appR (appL c X) Y)) (denote (appR (appL c' X) Y)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold fb2.
  destruct (hasNZ LL && rlen 2 RR && hasNZ RR)%bool eqn:HG; [|discriminate].
  apply andb_prop in HG as [HG HNR]. apply andb_prop in HG as [HNL _].
  assert (HM : macro (q, LL, s, RR) = Some (c', k) ->
               LB (denote (appR (appL (q, LL, s, RR) X) Y)) (denote (appR (appL c' X) Y)) k).
  { intro E. exists (N.to_nat k). split; [lia|]. apply macro_sound. cbn [appL appR].
    rewrite (macro_appR q (LL ++ X) s RR Y HNR), (macro_appL _ _ _ _ X _ _ HNL E). reflexivity. }
  destruct (is_wc (q, LL, s, RR)); [exact HM|].
  destruct (hasNZ (snd (takeP Pwin LL)) && shiftOK (q, LL, s, RR))%bool eqn:HT; [|exact HM].
  apply andb_prop in HT as [HT HS].
  destruct (shift (q, LL, s, RR)) as [[c1 k1]|] eqn:ES; [|exact HM].
  intro H. injection H as <- <-. exists (N.to_nat k1). split; [lia|]. apply shift_sound. cbn [appL appR].
  assert (HS2 : shiftOK (q, LL ++ X, s, RR) = true) by exact HS.
  rewrite (shift_appR q (LL ++ X) s RR Y HS2), (shift_appL _ _ _ _ X _ _ HT ES). reflexivity.
Qed.
Definition fbLR : lsmac := fun x => match x with
  | ((c, Z), ZL) => match fb2 c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end
  end.
Theorem fbLR_sound : LSound fbLR.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [fbLR]. destruct (fb2 c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-. cbn [sdenL]. unfold sden.
  exact (fb2_sound _ _ _ _ _ E).
Qed.
Lemma matL_app ZL1 : forall ZL2, matL (ZL1 ++ ZL2) = matL ZL1 ++ matL ZL2.
Proof.
  induction ZL1 as [|[l|a m] ZL1 IH]; intro ZL2; [reflexivity| |]; cbn [app matL]; rewrite IH, app_assoc; reflexivity.
Qed.
Lemma fdesc12_appL v c c2 X :
  try_fdesc12_vA (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_fdesc12_vA v c).
Proof.
  unfold try_fdesc12_vA, fdesc_out12_vA, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (_ || _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] Rt].
  - destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
    destruct (_ && _ && _)%bool; [|reflexivity].
    destruct (fdescA _ _ _ _ _ _ _ _) as [[[[q' s'] n'] A'] acc'].
    destruct (Nat.ltb q' q); [|reflexivity]. cbn [option_map appLk fst snd].
    rewrite app_assoc. reflexivity.
  - destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
    destruct (_ && _ && _)%bool; [|reflexivity].
    destruct (fdescA _ _ _ _ _ _ _ _) as [[[[q' s'] n'] A'] acc'].
    destruct (Nat.ltb q' q); [|reflexivity]. cbn [option_map appLk fst snd].
    rewrite app_assoc. reflexivity.
  - reflexivity.
Qed.
Definition fdescLR (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvS c with
      | Some v => if len3 v then match try_fdescS v c with Some (c1, ZL1) => Some (((c1, Z), ZL1 ++ ZL), 0%N) | None => None end
                  else None
      | None => None
      end
    else None
  end.
Theorem fdescLR_sound : LSound fdescLR.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct c as [[[q LL] s] RR]. cbn [fdescLR].
  destruct (len2 LL) eqn:H2; [|discriminate].
  destruct (mklmvS (q, LL, s, RR)) as [v|] eqn:Ev; [|discriminate]. destruct (len3 v) eqn:Hg; [|discriminate].
  destruct (try_fdescS v (q, LL, s, RR)) as [[c1 ZL1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  destruct (mklmvS_spec _ _ Ev) as [_ HX].
  set (Y := matI Z). set (X := matL ZL).
  pose proof (fdescF_rlocal v _ (appR (q, LL, s, RR) Y) c1 ZL1 Y Hg E) as E2.
  apply try_fdescS_spec in E2.
  pose proof (fdesc12_appL (vapp v Y) (appR (q, LL, s, RR) Y) (appL (appR (q, LL, s, RR) Y) X) X) as E3.
  rewrite E2 in E3. cbn [option_map appLk fst snd] in E3.
  pose proof (mklmv_appL q LL s (RR ++ Y) (vapp v Y) X (HX Y) H2) as E4.
  rewrite (try_fdesc12_vA_ok (appL (appR (q, LL, s, RR) Y) X) _ E4) in E3.
  pose proof (lin3s3_fdesc.try_fdesc_sound _ _ _ E3) as R.
  cbn [sdenL]. unfold sden. fold Y. rewrite matL_app. fold X. rewrite <- appL_app, <- !appL_appR.
  exact R.
Qed.
End lin3s15_lift.

Module lin3s16_ctrain.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s7_cells lin3s7_child lin3s8_bor
 lin3m3_child lin3s11_tape lin3r13_tlaw lin3r14_win lin3r14_train lin3r14_mf lin3s11_train lin3s15_child.
Local Open Scope N_scope.
Lemma gC_LpN j : gC j = 6 * LpN j.
Proof.
  unfold gC. rewrite N.shiftl_1_l. pose proof (gap_pow j) as H. lia.
Qed.
Section Climb.
Variables fu fc : nat.
Theorem chainG_train m : forall j P s xm rho D b acc kk rho' D', (S m <= j)%nat ->
  fsRun P rho D b (regGaps (S j) (S m)) = Some (kk, rho', D') ->
  chainG fu fc j P s (gC (S j)) (Some ((LpN P, xm, rho, D, b) : fstate)) acc =
  chainG fu fc (j - S m) (P + S m) (sOf xm (LpN (P + S m)) rho') (gC (S j - S m))
    (Some ((LpN (P + S m), xm, rho', D', pDp) : fstate)) (acc + 3 * kk).
Proof.
  induction m as [|m IH]; intros j P s xm rho D b acc kk rho' D' Hj Hr;
    (destruct j as [|j']; [lia|]);
    change (regGaps (S (S j')) (S ?m1)) with (6 * LpN (S (S j')) :: regGaps (S j') m1) in Hr;
    cbn [fsRun] in Hr; rewrite <- gC_LpN in Hr;
    destruct (fastStep8 P rho D b (gC (S (S j')))) as [[[k1 rho2] D2]|] eqn:Ef; try discriminate;
    cbn [chainG]; unfold fastOf8; rewrite Ef.
  - cbn [regGaps fsRun] in Hr. injection Hr as <- <- <-.
    replace (S j' - 1)%nat with j' by lia. replace (S (S j') - 1)%nat with (S j') by lia.
    replace (P + 1)%nat with (S P) by lia. cbn [LpN]. f_equal. lia.
  - destruct (fsRun (S P) rho2 D2 pDp (regGaps (S j') (S m))) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
    injection Hr as <- <- <-.
    replace (4 * LpN P + 1) with (LpN (S P)) by reflexivity.
    rewrite (IH j' (S P) _ xm rho2 D2 pDp _ k2 rho3 D3 ltac:(lia) Er).
    replace (j' - S m)%nat with (S j' - S (S m))%nat by lia.
    replace (S P + S m)%nat with (P + S (S m))%nat by lia.
    replace (S j' - S m)%nat with (S (S j') - S (S m))%nat by lia.
    f_equal. lia.
Qed.
Definition trainJ (j P : nat) (G : N) (f : option fstate) : option (nat * N * N * fstate * N) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    if (Nat.leb 1 j && (G =? gC (S j)) && (LP =? lin3e0_fastphi.LpF P) && trainChkN P (3 * rho - Dv) Dv b (S j) j)%bool
    then
      let '(rho', Dv') := regStateF P rho Dv b (S j) j in
      let LP' := lin3e0_fastphi.LpF (P + j) in
      Some ((P + j)%nat, sOf xm LP' rho', gC (S j - j), (LP', xm, rho', Dv', pDp), gS2C (S j) j + Dv - Dv' - bD b)
    else None
  | None => None
  end.
Definition sizeOK (j : nat) (f : option fstate) : bool :=
  match f with Some (_, _, rho, Dv, _) => (2 * 4 ^ N.of_nat (S (S j)) <=? 3 * rho - Dv) | None => false end.
Lemma trainJ_eq j P s G f acc r : FInv P s f -> trainJ j P G f = Some r ->
  let '(P', s', G', f', inc) := r in chainG fu fc 0 P' s' G' (Some f') (acc + inc) = chainG fu fc j P s G f acc.
Proof.
  destruct f as [[[[[LP xm] rho] Dv] b]|]; [|discriminate]. intros (HLP & Hs & HI). unfold trainJ.
  destruct (Nat.leb 1 j && (G =? gC (S j)) && (LP =? lin3e0_fastphi.LpF P) && trainChkN P (3 * rho - Dv) Dv b (S j) j)%bool
    eqn:Ec; [|discriminate].
  apply andb_prop in Ec as [Ec Ek]. apply andb_prop in Ec as [Ec _]. apply andb_prop in Ec as [Hj HG].
  apply Nat.leb_le in Hj. apply N.eqb_eq in HG. subst G LP.
  rewrite trainChkN_eq in Ek.
  destruct (trainChk_sound _ _ _ _ _ _ HI Ek) as (Hm & kk & rho' & Dv' & Hr).
  destruct (regState_ok P rho Dv b (S j) j kk rho' Dv' HI ltac:(lia) ltac:(lia) Hr) as [ES Ek3].
  rewrite regStateF_eq, ES. intro H. injection H as <-. cbv beta iota.
  destruct j as [|j0]; [lia|].
  pose proof (chainG_train j0 (S j0) P s xm rho Dv b acc kk rho' Dv' ltac:(lia) Hr) as E.
  rewrite E.
  rewrite lin3e0_fastphi.LpF_eq. replace (S j0 - S j0)%nat with 0%nat by lia.
  f_equal. lia.
Qed.
End Climb.
Local Close Scope N_scope.
Import lin3s14_lmove lin3s14_rmac2 lin3s15_lift.
End lin3s16_ctrain.

Module scout1_wlift.
Import lin3s4_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3e4_loc.
Definition liftW (f : mac) : smac := fun sc => let '(c, Z) := sc in
  match f c with Some (c', k) => Some ((c', Z), k) | None => None end.
Theorem liftW_sound f : WLoc f -> SMSound (liftW f).
Proof.
  intros Hf [c Z] [c' Z'] k. cbn [liftW]. destruct (f c) as [[c1 k1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <-. exact (Hf _ _ _ E (matI Z)).
Qed.
End scout1_wlift.
