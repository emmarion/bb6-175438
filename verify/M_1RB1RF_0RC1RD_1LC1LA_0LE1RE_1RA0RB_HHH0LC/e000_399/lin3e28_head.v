From L3 Require lin3c9_glue lin3d23_casc lin3d31_child lin3e15_psi lin3r20_jumpc lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3e17_word lin3e19_head.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Lemma resume1 w s K : NF w -> lin3s_frame.psweep [3] (enc (dg w ++ [0])) = Some (2 :: s :: K) ->
  lin3d23_casc.wfold (lin3c9_glue.c7toks (lin3d31_child.keyE 1) s ++ K) [Tp] = enc (2 :: dg w ++ [0; 1]).
Proof.
  intros Hn H.
  rewrite psweep_01 in H by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
  rewrite stk_snoc in H. cbn [Nat.add app] in H. injection H as E.
  cbn [lin3d31_child.keyE lin3c9_glue.c7toks app].
  assert (ES : 3 :: 2 :: s :: K = stk (1 :: dg w ++ [0; 1])).
  { unfold stk in *. cbn [map rev]. rewrite map_app, rev_app_distr. cbn [map rev app Nat.add].
    rewrite E. reflexivity. }
  rewrite ES.
  pose proof (walk_stk (1 :: dg w ++ [0; 1]) [Tp] ltac:(discriminate) eq_refl) as W.
  rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r. reflexivity.
Qed.
Lemma pdig_hl' y : nfz y = true -> pdig y = [phi_ y; plo y].
Proof. destruct y; cbn; intro H; try discriminate; reflexivity. Qed.
Lemma resume3 w y s K : NF (w ++ [y]) -> lin3s_frame.psweep [3] (enc (dg (w ++ [y]) ++ [0])) = Some (2 :: s :: K) ->
  lin3d23_casc.wfold (lin3c9_glue.c7toks (lin3d31_child.keyE 3) s ++ K) [Tp] = enc (2 :: dg w ++ [phi_ y; S (plo y); 1; 1]).
Proof.
  intros Hn H.
  rewrite psweep_01 in H by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
  apply NF_app in Hn as [Hw Hy]. pose proof (Forall_inv Hy) as Hy1. cbv beta in Hy1.
  rewrite dg_app in H. cbn [dg] in H. rewrite app_nil_r, (pdig_hl' y Hy1) in H.
  replace ((dg w ++ [phi_ y; plo y]) ++ [0]) with (((dg w ++ [phi_ y]) ++ [plo y]) ++ [0]) in H
    by (rewrite <- !app_assoc; reflexivity).
  rewrite !stk_snoc in H. cbn [Nat.add app] in H. injection H as E1 E2.
  cbn [lin3d31_child.keyE lin3c9_glue.c7toks app]. subst s.
  assert (ES : 3 :: 3 :: S (plo y + 2) :: K = stk (1 :: dg w ++ [phi_ y; S (plo y); 1; 1])).
  { rewrite <- E2. unfold stk. cbn [map rev]. rewrite !map_app, !rev_app_distr. cbn [map rev app Nat.add].
    rewrite <- ?app_assoc. reflexivity. }
  rewrite ES.
  pose proof (walk_stk (1 :: dg w ++ [phi_ y; S (plo y); 1; 1]) [Tp] ltac:(discriminate) eq_refl) as W.
  rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r. reflexivity.
Qed.
Lemma rndc_NF u : NF u -> rndc false u = (u, false, true).
Proof. intro H. pose proof (rndc_NF_nc u H [] false [] true eq_refl) as E. rewrite app_nil_r in E. exact E. Qed.
Theorem round_tail1 H w E : Forall (fun x => x <= 1) H -> ~ In pBp w -> Forall (fun x => x <= 1) E ->
  roundT (enc (2 :: H ++ dg w ++ E) ++ [T1]) tE =
  let '(w1, c1, _) := rndc false w in Some (enc (addLast c1 (2 :: H) ++ dg w1 ++ E ++ [0]), tE, 2).
Proof.
  intros HH Hb HE.
  change (enc (2 :: H ++ dg w ++ E)) with (Tp :: T1 :: enc (H ++ dg w ++ E)).
  cbn [app]. unfold roundT. rewrite !enc_app, <- !app_assoc.
  change [3] with (stk [1]). rewrite sw01 by exact HH. cbn [app].
  rewrite (sw_pairs w (1 :: H) _) by (discriminate || exact Hb).
  destruct (rndc false w) as [[w1 c1] e1].
  rewrite sw01 by exact HE.
  set (V := (addLast c1 (1 :: H) ++ dg w1) ++ E).
  assert (HVn : V <> []).
  { unfold V. intro Hn. apply app_eq_nil in Hn as [Hn _]. apply app_eq_nil in Hn as [Hn _].
    revert Hn. apply addLast_ne. discriminate. }
  cbn [sweepE endT Nat.leb Nat.sub repeat app].
  rewrite walk_stk by (try exact HVn; reflexivity).
  cbn [tl0]. unfold V. rewrite <- !app_assoc, inc_head_addLast, !enc_app. cbn [enc dt app]. rewrite <- !app_assoc.
  reflexivity.
Qed.
Theorem round_tail0 H w E x : Forall (fun x => x <= 1) H -> ~ In pBp w -> Forall (fun x => x <= 1) E -> x <= 1 ->
  roundT (enc (2 :: H ++ dg w ++ E ++ [x; 0])) tE =
  let '(w1, c1, _) := rndc false w in Some (enc (addLast c1 (2 :: H) ++ dg w1 ++ E ++ [S x; 0]), tE, 4).
Proof.
  intros HH Hb HE Hx.
  change (enc (2 :: H ++ dg w ++ E ++ [x; 0])) with (Tp :: T1 :: enc (H ++ dg w ++ E ++ [x; 0])).
  replace (H ++ dg w ++ E ++ [x; 0]) with (H ++ dg w ++ E ++ [x] ++ [0]) by reflexivity.
  unfold roundT. rewrite !enc_app.
  change [3] with (stk [1]). rewrite sw01 by exact HH. cbn [app].
  rewrite (sw_pairs w (1 :: H) _) by (discriminate || exact Hb).
  destruct (rndc false w) as [[w1 c1] e1].
  rewrite sw01 by exact HE.
  set (V := (addLast c1 (1 :: H) ++ dg w1) ++ E).
  assert (HVn : V <> []).
  { unfold V. intro Hn. apply app_eq_nil in Hn as [Hn _]. apply app_eq_nil in Hn as [Hn _].
    revert Hn. apply addLast_ne. discriminate. }
  rewrite (sw01 [x]) by (constructor; [exact Hx | constructor]). rewrite stk_snoc.
  assert (HEn : endT (2 :: (x + 2) :: stk V) tE = Some (stk (V ++ [S x]), [T1], tE, 4)).
  { rewrite stk_snoc. cbn [endT]. replace (S (x + 2)) with (S x + 2) by lia. reflexivity. }
  cbn [enc dt app sweepE]. rewrite HEn.
  rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate).
  cbn [tl0]. unfold V. rewrite <- !app_assoc, inc_head_addLast, !enc_app. cbn [enc dt app]. rewrite <- !app_assoc.
  reflexivity.
Qed.
Fixpoint rndK (k : nat) (w : list ps) : option (list ps * nat) :=
  match k with
  | O => Some (w, 0)
  | S k' => match rnd w with
            | (w', false, e) => match rndK k' w' with Some (w'', c) => Some (w'', (if e then 4 else 0) + c) | None => None end
            | _ => None
            end
  end.
Lemma rndK_app u : NF u -> forall k v v' c, rndK k v = Some (v', c) -> rndK k (u ++ v) = Some (u ++ v', c).
Proof.
  intros Hu. induction k as [|k IH]; intros v v' c H; cbn [rndK] in H |- *.
  - injection H as <- <-. reflexivity.
  - destruct (rnd v) as [[w1 [|]] e] eqn:E; [discriminate|].
    destruct (rndK k w1) as [[w2 c2]|] eqn:E2; [|discriminate]. injection H as <- <-.
    unfold rnd in *. rewrite (rndc_NF_nc u Hu v true w1 e E), (IH _ _ _ E2). reflexivity.
Qed.
Lemma rndK_iterC H : Forall (fun x => x <= 1) H -> forall k w w' c, rndK k w = Some (w', c) ->
  iterC k (enc (2 :: H ++ dg w ++ [0])) tE = Some (enc (2 :: H ++ dg w' ++ [0]), tE, c).
Proof.
  intros HH. induction k as [|k IH]; intros w w' c E; cbn [rndK] in E; cbn [iterC].
  - injection E as <- <-. reflexivity.
  - destruct (rnd w) as [[w1 [|]] e] eqn:Er; [discriminate|].
    destruct (rndK k w1) as [[w2 c2]|] eqn:E2; [|discriminate]. injection E as <- <-.
    pose proof (bridge H w tE HH (or_introl eq_refl)) as B. rewrite Er in B. cbn [addLast app] in B.
    rewrite B, (IH _ _ _ E2). reflexivity.
Qed.
Lemma iterC_add a : forall b X T Y T' u Z T'' u', iterC a X T = Some (Y, T', u) -> iterC b Y T' = Some (Z, T'', u') ->
  iterC (a + b) X T = Some (Z, T'', u + u').
Proof.
  induction a as [|a IH]; intros b X T Y T' u Z T'' u' H1 H2; cbn [iterC Nat.add] in *.
  - injection H1 as <- <- <-. exact H2.
  - destruct (roundT X T) as [[[Y1 T1] c1]|]; [|discriminate].
    destruct (iterC a Y1 T1) as [[[Y2 T2] c2]|] eqn:E; [|discriminate]. injection H1 as <- <- <-.
    rewrite (IH b _ _ _ _ _ _ _ _ E H2). f_equal. f_equal. lia.
Qed.
Theorem head1 x v k W0 c : NF (x :: v) -> rndK k (rpf f0 (plo x) v) = Some (W0, c) ->
  iterC (S k) (enc (2 :: dg (x :: v) ++ [0; 1])) tE = Some (enc ((2 :: [phi_ x]) ++ dg W0 ++ [0]), tE, 2 + c).
Proof.
  intros Hn HK. inversion Hn as [|? ? Hx Hv]; subst.
  pose proof (round_tail1 [] (x :: v) [0] (Forall_nil _) (NF_noBp _ Hn) ltac:(repeat constructor)) as R1.
  rewrite (rndc_NF _ Hn) in R1. cbn [addLast app] in R1.
  replace (enc (2 :: dg (x :: v) ++ [0; 1])) with (enc (2 :: dg (x :: v) ++ [0]) ++ [T1]).
  2:{ change (2 :: dg (x :: v) ++ [0; 1]) with ((2 :: dg (x :: v)) ++ [0; 1]).
      change (2 :: dg (x :: v) ++ [0]) with ((2 :: dg (x :: v)) ++ [0]). rewrite !enc_app, <- app_assoc. reflexivity. }
  change (S k) with (1 + k).
  apply (iterC_add 1 k _ _ (enc (2 :: dg (x :: v) ++ [0] ++ [0])) tE 2).
  - cbn [iterC]. rewrite R1. reflexivity.
  - destruct (head_round x v Hn) as (E0 & _ & _). cbn [app] in E0 |- *. rewrite E0.
    exact (rndK_iterC [phi_ x] ltac:(constructor; [apply phi_le1|constructor]) k _ _ _ HK).
Qed.
Definition f2 (b : nat) : ps := match b with O => pDp | _ => pBp end.
Lemma dg_rp2 v : forall b, NF v -> b <= 1 -> dg (rpf f2 b v) = b :: dg v ++ [2].
Proof.
  induction v as [|y v IH]; intros b Hn Hb.
  - cbn [rpf dg]. destruct b as [|[|b]]; [reflexivity|reflexivity|lia].
  - inversion Hn as [|? ? Hy Hv]; subst. cbn [rpf dg].
    rewrite pdig_mk by (try exact Hb; apply phi_le1). rewrite (IH _ Hv (plo_le1 y Hy)), (pdig_hl' y Hy). reflexivity.
Qed.
Local Open Scope N_scope.
Lemma Tv_f2 v b : (b <= 1)%nat -> NF v -> Tv (rpf f2 b v) + 4 = Tv (rpf f0 b v).
Proof.
  intros Hb Hn. rewrite !rpf_split, !Tv_app. cbn [length Tv].
  pose proof (lastb_le1 v b Hn Hb) as H. destruct (lastb b v) as [|[|k]]; [| |lia]; cbn; lia.
Qed.
Lemma nfrz_f2 v b : nfrz (rpf f2 b v) = 1.
Proof.
  rewrite rpf_split, lin3e15_psi.nfrz_app, (lin3r20_jumpc.nfrz_NF _ (NF_rpu v b)). cbn [nfrz].
  destruct (lastb b v); reflexivity.
Qed.
Local Close Scope N_scope.
Theorem head3 x vu : NF (x :: vu) ->
  let W0 := rpf f2 (plo x) (vu ++ [pB; pA; pA]) in
  iterC 2 (enc (2 :: dg (x :: vu ++ [pA; pD]) ++ [0; 2; 1; 1])) tE = Some (enc ((2 :: [phi_ x]) ++ dg W0 ++ [0]), tE, 6).
Proof.
  intro Hn. cbv zeta. inversion Hn as [|? ? Hx Hv]; subst.
  set (v3 := x :: vu).
  pose proof (round_tail1 [] (v3 ++ [pA; pD; pDp]) [1] (Forall_nil _)) as R1.
  rewrite (rndc_NF_nc v3 Hn [pA; pD; pDp] false [pA; pDp; pA] true eq_refl) in R1. cbn [addLast app] in R1.
  pose proof (round_tail0 [] (v3 ++ [pA; pDp; pA]) [] 1 (Forall_nil _)) as R2.
  rewrite (rndc_NF_nc v3 Hn [pA; pDp; pA] false [pB; pA; pA] true eq_refl) in R2. cbn [addLast app] in R2.
  assert (NB1 : ~ In pBp (v3 ++ [pA; pD; pDp])).
  { intro Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (NF_noBp _ Hn Hi)|].
    repeat (destruct Hi as [Hi|Hi]; [discriminate|]). exact Hi. }
  assert (NB2 : ~ In pBp (v3 ++ [pA; pDp; pA])).
  { intro Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (NF_noBp _ Hn Hi)|].
    repeat (destruct Hi as [Hi|Hi]; [discriminate|]). exact Hi. }
  specialize (R1 NB1 ltac:(repeat constructor)). specialize (R2 NB2 (Forall_nil _) ltac:(lia)).
  assert (ED : 2 :: dg (x :: vu ++ [pA; pD]) ++ [0; 2; 1; 1] = (2 :: dg (v3 ++ [pA; pD; pDp]) ++ [1]) ++ [1]).
  { unfold v3. change (x :: vu ++ [pA; pD]) with ((x :: vu) ++ [pA; pD]). rewrite !dg_app.
    generalize (dg (x :: vu)). intro D. cbn [dg pdig app]. rewrite <- !app_assoc. reflexivity. }
  assert (E0 : enc (2 :: dg (x :: vu ++ [pA; pD]) ++ [0; 2; 1; 1]) = enc (2 :: dg (v3 ++ [pA; pD; pDp]) ++ [1]) ++ [T1]).
  { rewrite ED, enc_app. reflexivity. }
  rewrite E0. cbn [iterC]. rewrite R1.
  replace (2 :: dg (v3 ++ [pA; pDp; pA]) ++ [1] ++ [0]) with (2 :: dg (v3 ++ [pA; pDp; pA]) ++ [1; 0]) by reflexivity.
  rewrite R2. f_equal. f_equal. f_equal.
  unfold v3. cbn [app dg].
  assert (Hn' : NF (vu ++ [pB; pA; pA])) by (apply NF_app; split; [exact Hv | repeat constructor]).
  rewrite (dg_rp2 _ _ Hn' (plo_le1 x Hx)), (pdig_hl' x Hx). cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.
