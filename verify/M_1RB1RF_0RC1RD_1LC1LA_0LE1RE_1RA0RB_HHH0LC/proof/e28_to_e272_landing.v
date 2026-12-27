(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d31_to_e16_pi d40_to_r20_jumpc e17_to_e19_step
 e19_chain_to_chain s_collision_to_shed.
From L3 Require lin3e19_can.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e28_head.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3e17_word lin3e19_head.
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
End lin3e28_head.

Module lin3e28_crit.
Import lin3k_phi lin3e0_fastphi lin3s7_blk.
Theorem okW_crit2 u v : NF u -> okW v ->
  Tv v + sD (u ++ v) + 7 <= 4 ^ N.of_nat (S (length v)) -> okW (u ++ v).
Proof.
  intros Hn Hok.
  induction u as [|y u IH]; intro Hs; [exact Hok|].
  inversion Hn as [|? ? Hy Hn']; subst.
  cbn [app okW]. split.
  - apply IH; [exact Hn'|]. pose proof (sD_suffix [y] (u ++ v)). cbn [app] in *. lia.
  - destruct y; try exact I; cbn in Hy; try discriminate.
    pose proof (T_rel (u ++ v)) as ET.
    rewrite Tv_app in ET.
    rewrite pow4_S in Hs.
    set (A := 4 ^ N.of_nat (length v)) in *.
    set (B := 4 ^ N.of_nat (S (length u))).
    pose proof (Tv_bnd u) as Hu. fold B in Hu.
    pose proof (sD_suffix [pA] (u ++ v)) as Hs2. cbn [app sD dlt] in Hs, Hs2.
    pose proof (LpN_q (length (u ++ v))) as HL.
    rewrite length_app in HL.
    replace (N.of_nat (S (length u + length v))) with (N.of_nat (S (length u)) + N.of_nat (length v)) in HL by lia.
    rewrite N.pow_add_r in HL. fold A B in HL.
    rewrite length_app.
    assert (A * Tv u + 4 * A <= B * A) by nia.
    lia.
Qed.
Import lin3r14_win lin3r20_jumpc lin3e19_can.
Lemma okW_win e n j : (j <= n)%nat -> okW (lowW e j) -> Tv (lowW e j) + 4 * N.of_nat n + 7 <= 4 ^ N.of_nat (S j) ->
  okW (lowW e n).
Proof.
  intros Hjn Hok Hs.
  destruct (lowW_hi (n - j) j e) as [u Eu]. replace (n - j + j)%nat with n in Eu by lia.
  pose proof (NF_lowW e n) as HN. pose proof (sD_NF_bnd _ HN) as B. rewrite lowW_length in B.
  rewrite Eu in HN, B |- *. apply okW_crit2; [exact (proj1 (proj1 (NF_app _ _) HN)) | exact Hok |]. rewrite lowW_length. lia.
Qed.
Definition crB (n j : nat) (e : N) : bool := okb (lowW e j) && (Tv (lowW e j) + 8 * N.of_nat n + 7 <=? 4 ^ N.of_nat (S j)).
Lemma crB_spec n j e : crB n j e = true -> okW (lowW e j) /\ Tv (lowW e j) + 8 * N.of_nat n + 7 <= 4 ^ N.of_nat (S j).
Proof. unfold crB. intro H. apply andb_prop in H as [H1 H2]. split; [exact (okb_ok _ H1) | apply N.leb_le; exact H2]. Qed.
Definition crB4 (n j : nat) (e : N) : bool := okb (lowW e j) && (Tv (lowW e j) + 4 * N.of_nat n + 7 <=? 4 ^ N.of_nat (S j)).
Lemma crB4_spec n j e : crB4 n j e = true -> okW (lowW e j) /\ Tv (lowW e j) + 4 * N.of_nat n + 7 <= 4 ^ N.of_nat (S j).
Proof. unfold crB4. intro H. apply andb_prop in H as [H1 H2]. split; [exact (okb_ok _ H1) | apply N.leb_le; exact H2]. Qed.
End lin3e28_crit.

Module lin3e28_step.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c3_marker lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells
 lin3r20_jumpc lin3e0_fastphi lin3e19_land lin3e19_head lin3e19_step lin3e19_chain.
Lemma okW_snocC w : NF w -> okW w -> w <> [] -> okW (w ++ [pC]).
Proof.
  intros Hn Hok Hne. destruct (exists_last Hne) as (u & y & ->).
  apply NF_app in Hn as [Hu Hy]. pose proof (Forall_inv Hy) as Hy1. cbv beta in Hy1.
  rewrite <- app_assoc. cbn [app].
  apply (okW_xfer 4 u Hu [y] [y; pC]); [lia | reflexivity | | exact Hok |].
  - destruct y; cbn in Hy1; try discriminate; vm_compute; discriminate.
  - destruct y; cbn in Hy1; try discriminate; cbn; repeat split; lia.
Qed.
Lemma snocC_word (h : nat) w : enc (2 :: h :: dg w ++ [0])%nat ++ dgt 0 ++ [T0] = enc (2 :: h :: dg (w ++ [pC]) ++ [0])%nat.
Proof.
  rewrite dg_app. cbn [dg pdig app].
  change (2 :: h :: dg w ++ [0])%nat with (([2; h] ++ dg w) ++ [0])%nat.
  change (2 :: h :: (dg w ++ [0; 0]) ++ [0])%nat with ([2; h] ++ (dg w ++ [0; 0]) ++ [0])%nat.
  rewrite !enc_app, <- !app_assoc. reflexivity.
Qed.
Theorem stepb_ex0 P s h wb G H h' w' : OSt P h wb s -> NF w' -> okW w' -> length w' = P -> (h' = 0 \/ h' = 1) -> 1 <= G ->
  Tv w' + hvO P h' + G + 4 * nfrz wb = Tv wb + hvO P h ->
  let s' := valW w' + offO P h' in let s2 := valW (w' ++ [pC]) + offO (S P) h' in
  stepb P s G H (s - s', 0%nat, 0%nat, S P, s2) = Some H /\ OSt (S P) h' (w' ++ [pC]) s2.
Proof.
  intros HS Hn Hok Hl Hh HG E. cbv zeta.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & _ & _ & _ & _ & Hpsi).
  assert (HP : (1 <= P)%nat) by (destruct HS as (_ & _ & _ & _ & HP & _); exact HP).
  pose proof (OSt_NF P h' w' Hn Hok Hl HP Hh) as HS'.
  destruct (OSt_facts _ _ _ _ HS') as (Hs' & _ & _ & _ & _ & Hphi' & Hpsi').
  rewrite (nfrz_NF w' Hn) in Hpsi'.
  assert (Epsi : (psi (FO P tE) (valW w' + offO P h') = psi (FO P tE) s - Z.of_N G)%Z) by lia.
  destruct (OSt_land P s h' w' _ G Hs HS' HG Epsi) as [Hle Hu].
  assert (Hne : w' <> []) by (intro E0; subst w'; cbn in Hl; lia).
  assert (Hn2 : NF (w' ++ [pC])) by (apply NF_app; split; [exact Hn | repeat constructor]).
  assert (Hl2 : length (w' ++ [pC]) = S P) by (rewrite length_app; cbn; lia).
  pose proof (OSt_NF (S P) h' (w' ++ [pC]) Hn2 (okW_snocC w' Hn Hok Hne) Hl2 ltac:(lia) Hh) as HS2.
  destruct (OSt_facts _ _ _ _ HS2) as (Hs2 & _ & _ & _ & _ & Hphi2 & _).
  split; [|exact HS2].
  set (s' := valW w' + offO P h') in *. set (s2 := valW (w' ++ [pC]) + offO (S P) h') in *.
  unfold stepb.
  assert (B1 : ((s - s' <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s (s - s') + N.of_nat 0 =? G))%bool = true).
  { rewrite Hu. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | apply N.eqb_eq]; lia. }
  rewrite B1. cbn [iterC]. replace (s - (s - s')) with s' by lia.
  rewrite Hphi', snocC_word, <- Hphi2, rts_eqb_refl. cbn [andb].
  assert (B2 : (s2 <=? 2 * LpN (S P)) = true) by (apply N.leb_le; exact Hs2).
  rewrite B2. cbn [N.of_nat]. replace (0 <=? H) with true by (symmetry; apply N.leb_le; lia).
  cbn [andb]. rewrite N.sub_0_r. reflexivity.
Qed.
Theorem chain0_ex P s h wb G H Hs h' w' : OSt P h wb s -> NF w' -> okW w' -> length w' = P -> (h' = 0 \/ h' = 1) -> 1 <= G ->
  Tv w' + hvO P h' + G + 4 * nfrz wb = Tv wb + hvO P h ->
  ChOK (S P) h' (w' ++ [pC]) H Hs ->
  exists cs fin sf, chainb P s G (H :: Hs) cs fin = Some ((P + length Hs + 3)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (P + length Hs + 3).
Proof.
  intros HS Hn Hok Hl Hh HG E HC.
  destruct (stepb_ex0 P s h wb G H h' w' HS Hn Hok Hl Hh HG E) as [St HS2].
  destruct (chain_ex Hs _ _ _ _ _ HS2 HC) as (cs & fin & sf & Ec & Hsf).
  exists ((s - (valW w' + offO P h'), 0%nat, 0%nat, S P, valW (w' ++ [pC]) + offO (S P) h') :: cs), fin, sf.
  cbn [chainb]. rewrite St.
  replace (P + length Hs + 3)%nat with (S P + length Hs + 2)%nat by lia. split; [exact Ec | exact Hsf].
Qed.
Theorem cert_exG P rho gbc c Yd (gc kr ur : nat) wJ h0 W0 :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> (gc <= 3)%nat -> 1 + N.of_nat gc <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF wJ -> okW wJ -> length wJ = S P ->
  (psi (FE (S P) tE) (valW wJ) = psi (FE (S P) tE) rho - Z.of_N (gbc - N.of_nat gc))%Z ->
  (forall s K, lin3s_frame.psweep [3%nat] (enc (dg wJ ++ [0])%nat) = Some (2 :: s :: K)%nat ->
     iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE =
     Some (enc ((2 :: [N.to_nat h0]) ++ dg W0 ++ [0])%nat, tE, ur)) ->
  (h0 = 0 \/ h0 = 1) -> okW W0 -> fzl W0 = true -> length W0 = S P -> 1 <= valW W0 ->
  N.of_nat ur <= 6 * LpN P ->
  (exists cs fin sf, chainb (S P) (valW W0 + offO (S P) h0) (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6]) cs fin =
                       Some ((2 * P + 3)%nat, sf, 4%nat) /\ sf <= 2 * LpN (2 * P + 3)) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hgc Hg Ed EY Hn Hok Hl Epsi Hhead Hh0 Hok0 Hf0 Hl0 Hv0 Hur HC.
  destruct (psweep_ex wJ Hn ltac:(intro E; rewrite E in Hl; discriminate)) as (s & K & Eps).
  apply (cert_exA _ P rho gbc c Yd gc kr ur wJ h0 W0 s K); try assumption.
  - apply fzl_NF. exact Hn.
  - exact (proj1 (resume0 wJ s K Hn Eps)).
  - exact (Hhead s K Eps).
  - unfold OSt. repeat split; try assumption. lia.
Qed.
End lin3e28_step.

Module lin3xs8_can.
(* the second climb: both lin3e31_child and tail_ex_sharp below use it *)
Import lin3k_phi lin3b1_jump lin3d31_child lin3s7_blk lin3s7_cells lin3r14_win lin3r20_jumpc lin3e0_fastphi lin3e16_child lin3e19_land lin3e19_chain
 lin3e19_can lin3e28_step lin3e28_crit.
Section Climb3.
Variables (n k0 j : nat) (e1 : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= j)%nat.
Hypothesis Hn : (2 * k0 + j + 2 <= n)%nat.
Hypothesis Hsz : 8 * N.of_nat n + 7 <= p4 k0.
Hypothesis He4 : e1 mod 4 = 0.
Hypothesis Hwj : okW (lowW e1 j).
Hypothesis Hcr : Tv (lowW e1 j) + 4 * N.of_nat n + 15 <= p4 (S j).
Let a4' := a4 j e1 He4.
Lemma okWW3 t M e : InvW j e1 t e -> (j + t <= M)%nat -> (M <= S n + t)%nat -> okW (lowW e M).
Proof.
  intros HI HM HMn. unfold InvW in HI.
  destruct (lowW_hi (M - (j + t)) (j + t) e) as [u Eu]. replace (M - (j + t) + (j + t))%nat with M in Eu by (clear - HM; lia).
  assert (Ev : lowW e (j + t) = lowW e1 j ++ repeat pD t).
  { rewrite lin3r20_jumpc.lowW_mod, HI, (lowW_shift _ j t a4'), <- lin3r20_jumpc.lowW_mod. reflexivity. }
  pose proof (NF_lowW e M) as HN. pose proof (sD_NF_bnd _ HN) as B. rewrite lowW_length in B.
  rewrite Eu, Ev in HN, B |- *. apply okW_crit2; [exact (proj1 (proj1 (NF_app _ _) HN)) | apply okW_snocD; [apply NF_lowW | exact Hwj] |].
  rewrite Tv_app, Tv_repD, repeat_length, length_app, lowW_length, repeat_length.
  replace (N.of_nat (S (j + t))) with (N.of_nat t + N.of_nat (S j)) by (clear; lia). rewrite N.pow_add_r.
  assert (Hpt : N.of_nat t + 1 <= 4 ^ N.of_nat t).
  { pose proof (N.pow_gt_lin_r 4 (N.of_nat t) ltac:(lia)). lia. }
  pose proof Hcr as Hcr'. revert Hcr' B Hpt.
  generalize (Tv (lowW e1 j)), (4 ^ N.of_nat (S j)), (4 ^ N.of_nat t), (sD (u ++ lowW e1 j ++ repeat pD t)).
  clear - HMn. intros T Q X D Hcr B Hp.
  assert (H1 : (T + 4 * N.of_nat n + 15) * X <= Q * X) by (apply N.mul_le_mono_r; exact Hcr).
  assert (H2 : (4 * N.of_nat n + 15) * (N.of_nat t + 1) <= (4 * N.of_nat n + 15) * X) by (apply N.mul_le_mono_l; exact Hp).
  assert (H3 : D <= 4 * N.of_nat (S n + t)) by lia.
  nia.
Qed.
Theorem climb3 : 2 * p4 (n - 1) < 15 * e1 -> e1 < 2 * p4 (S (S n)) ->
  okW (lowW e1 (S n)) /\ ChOK (S (S n)) (hOf (S n) e1) (lowW e1 (S n) ++ [pDp]) (Gq (n - 3)) (Hq (n - 3)).
Proof.
  intros Hlo Hhi. apply (climbG n k0 j e1 (S n) Hk0 Hkj Hsz He4); try (clear - Hn Hk0; lia); [|replace (n - 3 + 2)%nat with (n - 1)%nat by (clear - Hn Hk0; lia); exact Hlo|exact Hhi].
  intros t M e Ht EM HI. apply (okWW3 t M e HI); clear - Ht EM Hn; lia.
Qed.
End Climb3.
Theorem tail_ex_sharp P k0 j ea : let n := S P in let eb := 4 * ea + 8 - 2 * p4 (n - 1) in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  ea mod 4 = 0 -> 8 * p4 (n - 1) < 15 * (ea + 2) -> ea < 2 * p4 (S n) ->
  okW (lowW ea j) -> Tv (lowW ea j) + 4 * N.of_nat n + 7 <= p4 (S j) ->
  okW (lowW eb j) -> Tv (lowW eb j) + 8 * N.of_nat n + 7 <= p4 (S j) ->
  forall s0 h0 W0 G, OSt n h0 W0 s0 -> 1 <= G -> ea + G + 4 * nfrz W0 = Tv W0 + hvO n h0 ->
  exists cs fin sf, chainb n s0 G (gapsN (P - 1) ++ [6]) cs fin = Some ((2 * P + 3)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (2 * P + 3).
Proof.
  intros n eb Hk0 Hkj Hn Hsz He4 Hlo Hhi Hwa Hca Hwb Hcb s0 h0 W0 G HS HG EV.
  assert (Hpj : p4 k0 <= p4 j) by (apply N.pow_le_mono_r; [lia | clear - Hkj; lia]).
  assert (Hs4 : 4 * N.of_nat n + 7 <= p4 j) by (clear - Hsz Hpj; lia).
  assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia). assert (Hjn : (j <= n)%nat) by (clear - Hn; lia).
  pose proof (okW_win ea n j Hjn Hwa Hca) as Hok1.
  destruct (dec_val n ea He4 Hhi) as [Hh1 Ev1].
  assert (Hn3 : (3 <= n)%nat) by (clear - Hn Hk0 Hkj; lia).
  assert (Epn : p4 n = 4 * p4 (n - 1)).
  { replace n with (S (n - 1)) at 1 by (clear - Hn3; lia). apply pow4_S. }
  assert (Epn1 : p4 (n - 1) = 4 * p4 (n - 2)).
  { replace (n - 1)%nat with (S (n - 2)) at 1 by (clear - Hn3; lia). apply pow4_S. }
  assert (Hb4 : eb mod 4 = 0).
  { unfold eb. rewrite Epn1. replace (4 * ea + 8 - 2 * (4 * p4 (n - 2))) with (4 * (ea + 2) - 4 * (2 * p4 (n - 2))) by (clear; lia).
    apply sub_mod4. clear - Hlo Epn1. lia. }
  assert (Hblo : 2 * p4 (n - 1) < 15 * eb) by (unfold eb; revert Hlo; generalize (p4 (n - 1)); clear; intros; lia).
  assert (Hbhi : eb < 2 * p4 (S (S n))).
  { unfold eb. rewrite (pow4_S (S n)). pose proof (p4_pos (n - 2)) as Hp2. revert Hhi Epn1 Hp2.
    generalize (p4 (n - 1)), (p4 (n - 2)), (p4 (S n)). clear. intros. lia. }
  destruct (climb3 n k0 j eb Hk0 Hkj Hn Hsz Hb4 Hwb ltac:(clear - Hcb Hn3; lia) Hblo Hbhi) as [Hok2 HC2].
  destruct (dec_val (S n) eb Hb4 Hbhi) as [Hh2 Ev2].
  assert (EG : gapsN (P - 1) ++ [6] = Gq (n - 2) :: Hq (n - 2)).
  { rewrite <- Hq_S. unfold n. clear - Hn3. destruct P as [|P']; [exfalso; unfold n in Hn3; lia|].
    replace (S (S P') - 2)%nat with P' by lia. replace (S P' - 1)%nat with P' by lia. reflexivity. }
  rewrite EG.
  assert (EH : Hq (n - 2) = Gq (n - 3) :: Hq (n - 3)).
  { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3; lia). apply Hq_S. }
  assert (HC : ChOK (S n) (hOf n ea) (lowW ea n ++ [pC]) (Gq (n - 2)) (Hq (n - 2))).
  { rewrite EH. cbn [ChOK]. exists (hOf (S n) eb), (lowW eb (S n)).
    split; [apply NF_lowW|]. split; [exact Hok2|]. split; [apply lowW_length|]. split; [exact Hh2|].
    assert (EGq : Gq (n - 2) = 6 * LpN (n - 2)).
    { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3 Hn Hk0 Hkj; lia). reflexivity. }
    pose proof (LpN_q (n - 2)) as HL. replace (S (n - 2)) with (n - 1)%nat in HL by (clear - Hn3; lia).
    split; [rewrite EGq; pose proof (LpN_pos (n - 2)); (clear - Epn1 Ev1 HL Hb4 He4 Hj1 Hn3 eb n; lia)|].
    split; [|exact HC2].
    assert (Hnf : nfrz (lowW ea n ++ [pC]) = 0).
    { apply nfrz_NF. apply NF_app. split; [apply NF_lowW | repeat constructor]. }
    rewrite Hnf, (hvO_S n (hOf n ea)), Tv_app. cbn [length Tv tdg]. change (4 ^ N.of_nat 1) with 4.
    rewrite EGq. assert (Eeb : eb = 4 * ea + 8 - 2 * p4 (n - 1)) by reflexivity.
    clear - Ev1 Ev2 HL Eeb Hlo. lia. }
  destruct (chain0_ex n s0 h0 W0 G (Gq (n - 2)) (Hq (n - 2)) (hOf n ea) (lowW ea n) HS (NF_lowW _ _) Hok1
              (lowW_length _ _) Hh1 HG ltac:(clear - EV Ev1; lia) HC) as (cs & fin & sf & Ec & Hsf).
  assert (EL : (n + length (Hq (n - 2)) + 3 = 2 * P + 3)%nat).
  { rewrite EH. cbn [length].
    assert (LH : forall q, length (Hq q) = q).
    { intro q. destruct q as [|q']; [reflexivity|]. cbn [Hq]. rewrite length_app, gapsN_len. cbn. (clear; lia). }
    rewrite LH. unfold n. clear - Hn3. unfold n in Hn3. lia. }
  rewrite EL in Ec, Hsf. exists cs, fin, sf. split; assumption.
Qed.
End lin3xs8_can.

Module lin3e31_child.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk
 lin3s7_cells lin3r20_round lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e16_child lin3e19_land lin3e19_head lin3e19_step lin3e19_chain lin3e19_can
 lin3e28_head lin3e28_crit lin3xs8_can List Arith Lia NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma psweep_01app D : forall L R, Forall (fun x => x <= 1) D ->
  lin3s_frame.psweep L (enc D ++ R) = lin3s_frame.psweep (stk D ++ L) R.
Proof.
  induction D as [|d D IH]; intros L R H; [reflexivity|].
  inversion H as [|? ? Hd HD]; subst.
  assert (ES : stk (d :: D) ++ L = stk D ++ (d + 2) :: L).
  { unfold stk. cbn [map rev]. rewrite <- app_assoc. reflexivity. }
  rewrite ES. cbn [enc]. rewrite <- app_assoc.
  destruct d as [|[|d]]; [| |lia]; cbn [dt repeat app lin3s_frame.psweep Nat.add]; apply IH; exact HD.
Qed.
Lemma psweepF v : NF v ->
  lin3s_frame.psweep [3] (enc (dg (v ++ [pA; pDp]) ++ [0%nat])) = Some (2 :: 2 :: 3 :: 3 :: 3 :: stk (dg v) ++ [3]).
Proof.
  intro Hn. rewrite dg_app. cbn [dg pdig app]. rewrite <- app_assoc. cbn [app].
  rewrite enc_app, (psweep_01app _ _ _ (dg_le1 v Hn)). reflexivity.
Qed.
Lemma resume2F v : lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 2) 2 ++ 3 :: 3 :: 3 :: stk (dg v) ++ [3]) [Tp] =
  enc (2 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat).
Proof.
  cbn [keyE lin3c9_glue.c7toks app].
  assert (ES : 2 :: 3 :: 3 :: 3 :: 3 :: 3 :: stk (dg v) ++ [3] = stk (1 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat)).
  { unfold stk. cbn [map rev]. rewrite !map_app, !rev_app_distr. cbn [map rev app Nat.add]. reflexivity. }
  rewrite ES.
  pose proof (walk_stk (1 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat) [Tp] ltac:(discriminate) eq_refl) as W.
  rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r. reflexivity.
Qed.
Lemma dg_rpu v : forall b, NF v -> b <= 1 -> b :: dg v = dg (rpu b v) ++ [lastb b v].
Proof.
  induction v as [|y v IH]; intros b Hn Hb; [reflexivity|].
  inversion Hn as [|? ? Hy Hv]; subst.
  cbn [rpu dg lastb]. rewrite (pdig_mk b (phi_ y) Hb (phi_le1 y)), (pdig_hl' y Hy).
  cbn [app]. rewrite (IH (plo y) Hv (plo_le1 y Hy)). reflexivity.
Qed.
Lemma lastb_snoc v y : forall b, lastb b (v ++ [y]) = plo y.
Proof. induction v as [|z v IH]; intro b; [reflexivity|]. cbn [app lastb]. apply IH. Qed.
Definition Rof (x : ps) (v' : list ps) : list ps := rpu (plo x) (v' ++ [pB; pB]) ++ [pB].
Lemma head2F x v' : NF (x :: v') ->
  enc (2 :: dg (x :: v') ++ [1; 1; 1; 1; 1; 0]%nat) = enc ((2 :: [phi_ x]) ++ dg (Rof x v') ++ [0%nat]).
Proof.
  intro Hn. inversion Hn as [|? ? Hx Hv]; subst. f_equal. unfold Rof.
  assert (HV : NF (v' ++ [pB; pB])) by (apply NF_app; split; [exact Hv | repeat constructor]).
  pose proof (dg_rpu (v' ++ [pB; pB]) (plo x) HV (plo_le1 x Hx)) as E.
  replace (v' ++ [pB; pB]) with ((v' ++ [pB]) ++ [pB]) in E at 3 by (rewrite <- app_assoc; reflexivity).
  rewrite lastb_snoc in E. cbn [plo] in E.
  cbn [dg app]. rewrite (pdig_hl' x Hx). cbn [app]. do 2 f_equal.
  rewrite (dg_app (rpu _ _) [pB]). cbn [dg pdig app]. rewrite <- app_assoc. cbn [app].
  assert (E2 : dg v' ++ [1; 1; 1; 1; 1; 0]%nat = dg (v' ++ [pB; pB]) ++ [1; 0]%nat).
  { rewrite dg_app. cbn [dg pdig app]. rewrite <- app_assoc. reflexivity. }
  rewrite E2.
  change (plo x :: dg (v' ++ [pB; pB]) ++ [1; 0]%nat) with ((plo x :: dg (v' ++ [pB; pB])) ++ [1; 0]%nat).
  rewrite E, <- app_assoc. reflexivity.
Qed.
Local Open Scope N_scope.
Definition GSt (P : nat) (h : N) (w : list ps) (s : N) : Prop :=
  (h = 0 \/ h = 1) /\ okG w /\ length w = P /\ 1 <= idx w /\ s = idx w + offO P h.
Lemma GSt_facts P h w s : GSt P h w s ->
  s <= 2 * LpN P /\ phiON P s = (2 :: N.to_nat h :: dg w ++ [0])%nat /\
  (psi (FO P tE) s = Ev w + Z.of_N (hvO P h) - (4 * Z.of_nat P + 9))%Z.
Proof.
  intros (Hh & Hok & Hl & H1 & ->).
  destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (region_ok (FO P tE) h (idx w) HF Hlt H1 ltac:(discriminate) ltac:(intros _; exact Hh))
    as (R1 & R2 & R3 & R4).
  fold (offO P h) in R1, R2, R3, R4. cbn [maxSN] in R4.
  split; [exact R4|]. split.
  - unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq.
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (idx w + (LpN P + 1)) 0); [lia|].
      destruct (N.leb_spec (idx w + (LpN P + 1)) (LpN P)); [lia|].
      replace (idx w + (LpN P + 1) - LpN P - 1) with (idx w) by lia. rewrite Hb. reflexivity.
    + destruct (N.eqb_spec (idx w + 1) 0); [lia|]. destruct (N.leb_spec (idx w + 1) (LpN P)); [|lia].
      replace (idx w + 1 - 1) with (idx w) by lia. rewrite Hb. reflexivity.
  - rewrite (psi_fam_G (FO P tE) _ HF R4) by (rewrite R2; cbn [levF]; exact Hlt).
    rewrite R1, R2, R3. cbn [levF baseF tlen tc length]. rewrite Hb.
    pose proof (LpN_q P) as HL. unfold hvO, offO, offR. cbn [isOdd levF].
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb]; lia.
Qed.
Lemma GSt_blk P h r : (h = 0 \/ h = 1) -> 1 <= r -> r < LpN P -> GSt P h (blkN P r) (r + offO P h).
Proof.
  intros Hh H1 Hr. unfold GSt. rewrite (idx_blkN P r Hr).
  split; [exact Hh|]. split; [apply blk_okG; exact Hr|]. split; [apply blkN_length|]. split; [exact H1 | reflexivity].
Qed.
Theorem stepb_exK P s h wb G H h' X s' k2 W1 u s2 : OSt P h wb s -> GSt P h' X s' -> 3 <= G ->
  (Ev X + Z.of_N (hvO P h') + Z.of_N G = Z.of_N (Tv wb) - 4 * Z.of_N (nfrz wb) + Z.of_N (hvO P h) + 2)%Z ->
  rndK k2 (X ++ [pDp]) = Some (W1, u) -> OSt (S P) h' W1 s2 -> N.of_nat u <= H ->
  stepb P s G H (s - s', 2%nat, k2, S P, s2) = Some (H - N.of_nat u).
Proof.
  intros HS HG HG3 E HR HS2 Hu.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & _ & _ & _ & _ & Hpsi).
  destruct (GSt_facts _ _ _ _ HG) as (Hs' & Hphi' & Hpsi').
  destruct (OSt_facts _ _ _ _ HS2) as (Hs2 & _ & _ & _ & _ & Hphi2 & _).
  assert (Hh' : h' = 0 \/ h' = 1) by (destruct HG as (Hh & _); exact Hh).
  assert (Epsi : (psi (FO P tE) s' = psi (FO P tE) s - Z.of_N (G - 2))%Z) by lia.
  assert (HG2 : 1 <= G - 2) by lia.
  destruct (land (FO P tE) s s' (G - 2) (or_introl eq_refl) Hs Hs' HG2 Epsi) as [Hle Hus].
  unfold stepb.
  assert (B1 : ((s - s' <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s (s - s') + N.of_nat 2 =? G))%bool = true).
  { rewrite Hus. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | apply N.eqb_eq]; lia. }
  rewrite B1. replace (s - (s - s')) with s' by lia.
  rewrite Hphi', snoc_word.
  assert (HH : Forall (fun x => (x <= 1)%nat) [N.to_nat h']).
  { constructor; [destruct Hh' as [-> | ->]; cbn; lia | constructor]. }
  pose proof (rndK_iterC [N.to_nat h'] HH k2 _ _ _ HR) as HI.
  change (2 :: [N.to_nat h'] ++ dg (X ++ [pDp]) ++ [0])%nat with (2 :: N.to_nat h' :: dg (X ++ [pDp]) ++ [0])%nat in HI.
  rewrite HI.
  change (2 :: [N.to_nat h'] ++ dg W1 ++ [0])%nat with (2 :: N.to_nat h' :: dg W1 ++ [0])%nat.
  rewrite <- Hphi2, rts_eqb_refl.
  assert (B2 : (N.of_nat u <=? H) = true) by (apply N.leb_le; exact Hu).
  assert (B3 : (s2 <=? 2 * LpN (S P)) = true) by (apply N.leb_le; exact Hs2).
  rewrite B2, B3. reflexivity.
Qed.
Definition VZ (P : nat) (h : N) (w : list ps) : Z := (Z.of_N (Tv w) + Z.of_N (hvO P h) - 4 * Z.of_N (nfrz w))%Z.
Fixpoint VfinZ (G : N) (Hs : list N) (V : Z) : Z :=
  match Hs with H :: Hs' => VfinZ H Hs' (4 * (V + 2 - Z.of_N G) - 4)%Z | [] => (16 * V - 84)%Z end.
Lemma nfrz_snoc u v : NF u -> nfrz (u ++ v) = nfrz v.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [app nfrz]. rewrite Hx, IH. reflexivity. Qed.
Theorem chain_exV Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf hf wf, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
    OSt (P + length Hs + 2) hf wf sf /\ VZ (P + length Hs + 2) hf wf = VfinZ G Hs (VZ P h wb).
Proof.
  induction Hs as [|H Hs IH]; intros P h wb s G HS HC.
  - destruct HC as (-> & u & Hu & ->).
    destruct (finalb_ex P s h u HS Hu) as [F HSf].
    exists (@nil step), (1, 2%nat, 3%nat, S (S P), valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h),
      (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h), h, (u ++ [pC; pA; pC; pA; pDp]).
    cbn [length chainb VfinZ]. replace (P + 0 + 2)%nat with (S (S P)) by lia. split; [exact F|]. split; [exact HSf|].
    unfold VZ. rewrite !Tv_app, !(nfrz_snoc u _ Hu), !hvO_S. cbn [length Tv tdg nfrz nfz].
    change (4 ^ N.of_nat 5) with 1024. change (4 ^ N.of_nat 4) with 256. change (4 ^ N.of_nat 3) with 64.
    change (4 ^ N.of_nat 2) with 16. change (4 ^ N.of_nat 1) with 4. lia.
  - destruct HC as (h' & w' & Hn & Hok & Hl & Hh & HG & E & HC').
    destruct (stepb_ex P s h wb G H h' w' HS Hn Hok Hl Hh HG E) as [St HS2].
    destruct (IH _ _ _ _ _ HS2 HC') as (cs & fin & sf & hf & wf & Ec & HSf & EV).
    exists ((s - (valW w' + offO P h'), 2%nat, 0%nat, S P, valW (w' ++ [pDp]) + offO (S P) h') :: cs), fin, sf, hf, wf.
    cbn [length chainb VfinZ]. rewrite St.
    replace (P + S (length Hs) + 2)%nat with (S P + length Hs + 2)%nat by lia. split; [exact Ec|]. split; [exact HSf|].
    rewrite EV. f_equal. unfold VZ. rewrite Tv_app, (nfrz_Dp w' Hn), hvO_S. cbn [length Tv tdg].
    change (4 ^ N.of_nat 1) with 4. lia.
Qed.
Theorem chainK_ex P s h wb G H Hs h' X s' k2 W1 u s2 : OSt P h wb s -> GSt P h' X s' -> 3 <= G ->
  (Ev X + Z.of_N (hvO P h') + Z.of_N G = Z.of_N (Tv wb) - 4 * Z.of_N (nfrz wb) + Z.of_N (hvO P h) + 2)%Z ->
  rndK k2 (X ++ [pDp]) = Some (W1, u) -> OSt (S P) h' W1 s2 -> N.of_nat u <= H ->
  ChOK (S P) h' W1 (H - N.of_nat u) Hs ->
  exists cs fin sf hf wf, chainb P s G (H :: Hs) cs fin = Some ((P + length Hs + 3)%nat, sf, 4%nat) /\
    OSt (P + length Hs + 3) hf wf sf /\ VZ (P + length Hs + 3) hf wf = VfinZ (H - N.of_nat u) Hs (VZ (S P) h' W1).
Proof.
  intros HS HG HG3 E HR HS2 Hu HC.
  pose proof (stepb_exK P s h wb G H h' X s' k2 W1 u s2 HS HG HG3 E HR HS2 Hu) as E1.
  destruct (chain_exV Hs (S P) h' W1 s2 (H - N.of_nat u) HS2 HC) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  replace (S P + length Hs + 2)%nat with (P + length Hs + 3)%nat in Ec, HSf, EV by lia.
  exists ((s - s', 2%nat, k2, S P, s2) :: cs), fin, sf, hf, wf. split; [|split; [exact HSf | exact EV]].
  cbn [chainb]. rewrite E1. exact Ec.
Qed.
Definition VoutZ (P : nat) (eb : N) : Z := VfinZ (Gq (S P - 3)) (Hq (S P - 3)) (4 * Z.of_N eb - 4)%Z.
Theorem tailK_ex P k0 j h0 W0 s0 G0 h1 r1 k2 W1 u eb : let n := S P in
  (2 <= P)%nat -> (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  OSt n h0 W0 s0 -> 3 <= G0 ->
  (h1 = 0 \/ h1 = 1) -> 1 <= r1 -> r1 < LpN n ->
  (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N G0 = Z.of_N (Tv W0) - 4 * Z.of_N (nfrz W0) + Z.of_N (hvO n h0) + 2)%Z ->
  rndK k2 (blkN n r1 ++ [pDp]) = Some (W1, u) ->
  NF W1 -> okW W1 -> length W1 = S n ->
  N.of_nat u + 3 <= 6 * LpN (n - 2) ->
  eb + (6 * LpN (n - 2) - N.of_nat u) = Tv W1 + hvO (S n) h1 + 2 ->
  eb mod 4 = 0 -> p4 (n - 1) <= eb -> eb < 2 * p4 (S (S n)) ->
  okW (lowW eb j) -> Tv (lowW eb j) + 4 * N.of_nat n + 15 <= p4 (S j) ->
  exists cs fin sf hf wf, chainb n s0 G0 (gapsN (P - 1) ++ [6]) cs fin = Some ((2 * P + 3)%nat, sf, 4%nat) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P eb.
Proof.
  intros n HP Hk0 Hkj Hn Hsz HS HG3 Hh1 Hr1 Hr1L EX HR HN1 Hok1 Hl1 Hu Eeb Hb4 Hblo Hbhi Hwb Hcb.
  assert (Hn3 : (3 <= n)%nat) by (unfold n; clear - HP; lia).
  destruct (climb3 n k0 j eb Hk0 Hkj Hn Hsz Hb4 Hwb Hcb ltac:(pose proof (p4_pos (n - 1)); clear - Hblo H; lia) Hbhi) as [Hok2 HC2].
  destruct (dec_val (S n) eb Hb4 Hbhi) as [Hh2 Ev2].
  assert (EG : gapsN (P - 1) ++ [6] = Gq (n - 2) :: Hq (n - 2)).
  { rewrite <- Hq_S. unfold n. clear - HP. destruct P as [|P']; [lia|].
    replace (S (S P') - 2)%nat with P' by lia. replace (S P' - 1)%nat with P' by lia. reflexivity. }
  assert (EH : Hq (n - 2) = Gq (n - 3) :: Hq (n - 3)).
  { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3; lia). apply Hq_S. }
  assert (EGq : Gq (n - 2) = 6 * LpN (n - 2)).
  { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3; lia). reflexivity. }
  rewrite EG.
  pose proof (GSt_blk n h1 r1 Hh1 Hr1 Hr1L) as HG.
  pose proof (OSt_NF (S n) h1 W1 HN1 Hok1 Hl1 ltac:(clear - Hn3 n;lia) Hh1) as HS1.
  assert (HC : ChOK (S n) h1 W1 (Gq (n - 2) - N.of_nat u) (Hq (n - 2))).
  { rewrite EH, EGq. cbn [ChOK]. exists (hOf (S n) eb), (lowW eb (S n)).
    split; [apply NF_lowW|]. split; [exact Hok2|]. split; [apply lowW_length|]. split; [exact Hh2|].
    split; [clear - Hu; lia|]. split; [|exact HC2].
    rewrite (nfrz_NF W1 HN1). clear - Ev2 Eeb Hu. lia. }
  assert (Hu' : N.of_nat u <= Gq (n - 2)) by (rewrite EGq; clear - Hu; lia).
  destruct (chainK_ex n s0 h0 W0 G0 (Gq (n - 2)) (Hq (n - 2)) h1 (blkN n r1) (r1 + offO n h1) k2 W1 u
              (valW W1 + offO (S n) h1) HS HG HG3 EX HR HS1 Hu' HC) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  assert (EL : (n + length (Hq (n - 2)) + 3 = 2 * P + 3)%nat).
  { assert (LH : forall q, length (Hq q) = q).
    { intro q. destruct q as [|q']; [reflexivity|]. cbn [Hq]. rewrite length_app, gapsN_len. cbn. clear;lia. }
    rewrite LH. unfold n. clear - HP. lia. }
  rewrite EL in Ec, HSf, EV. exists cs, fin, sf, hf, wf. split; [exact Ec|]. split; [exact HSf|].
  rewrite EV. unfold VoutZ. fold n. rewrite EH. cbn [VfinZ]. f_equal.
  unfold VZ. rewrite (nfrz_NF W1 HN1). rewrite EGq. clear - Eeb Hu. lia.
Qed.
Theorem cert_F2 P rho gbc c Yd x v' kr ur W0 k0 j h1 r1 k2 W1 u eb : let n := S P in
  let wJ := (x :: v') ++ [pA; pDp] in let h0 := N.of_nat (phi_ x) in
  (2 <= P)%nat -> rho <= LpN n - 1 -> 3 <= gbc ->
  dsweep (VplN n) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF (x :: v') -> okW wJ -> length wJ = n ->
  (psi (FE n tE) (valW wJ) = psi (FE n tE) rho - Z.of_N (gbc - 2))%Z ->
  rndK kr (Rof x v') = Some (W0, ur) ->
  NF W0 -> okW W0 -> length W0 = n -> N.of_nat ur + 3 <= 6 * LpN P ->
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  (h1 = 0 \/ h1 = 1) -> 1 <= r1 -> r1 < LpN n ->
  (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N (6 * LpN P - N.of_nat ur) =
   Z.of_N (Tv W0) + Z.of_N (hvO n h0) + 2)%Z ->
  rndK k2 (blkN n r1 ++ [pDp]) = Some (W1, u) ->
  NF W1 -> okW W1 -> length W1 = S n ->
  N.of_nat u + 3 <= 6 * LpN (n - 2) ->
  eb + (6 * LpN (n - 2) - N.of_nat u) = Tv W1 + hvO (S n) h1 + 2 ->
  eb mod 4 = 0 -> p4 (n - 1) <= eb -> eb < 2 * p4 (S (S n)) ->
  okW (lowW eb j) -> Tv (lowW eb j) + 4 * N.of_nat n + 15 <= p4 (S j) ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P eb.
Proof.
  intros n wJ h0 HP Hr Hg Ed EY Hn Hok Hl Epsi HR0 HN0 Hok0 Hl0 Hur Hk0 Hkj Hnn Hsz Hh1 Hr1 Hr1L EX HR1 HN1 Hok1 Hl1 Hu
         Eeb Hb4 Hblo Hbhi Hwb Hcb.
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (HS0 : OSt n h0 W0 (valW W0 + offO n h0)) by (apply OSt_NF; [exact HN0 | exact Hok0 | exact Hl0 | unfold n; (clear - HP; lia) | exact Hh0]).
  assert (EX' : (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N (6 * LpN P - N.of_nat ur) =
                 Z.of_N (Tv W0) - 4 * Z.of_N (nfrz W0) + Z.of_N (hvO n h0) + 2)%Z)
    by (rewrite (nfrz_NF W0 HN0); (clear - EX HP Hg Hu Hur h0 n; lia)).
  destruct (tailK_ex P k0 j h0 W0 _ (6 * LpN P - N.of_nat ur) h1 r1 k2 W1 u eb HP Hk0 Hkj Hnn Hsz HS0 ltac:((clear - HP Hg Hu Hur n; lia))
              Hh1 Hr1 Hr1L EX' HR1 HN1 Hok1 Hl1 Hu Eeb Hb4 Hblo Hbhi Hwb Hcb) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  fold n in Ec.
  assert (HE : ESt n wJ (valW wJ)).
  { unfold ESt. split; [exact Hok|]. split.
    - unfold wJ. replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
      apply fzl_Dp. apply NF_app. split; [exact Hn | repeat constructor].
    - split; [exact Hl|]. split; [unfold n; (clear - HP; lia) | reflexivity]. }
  destruct HE as (_ & Hf & _ & _ & _).
  assert (HH : Forall (fun y => (y <= 1)%nat) [phi_ x]) by (constructor; [apply phi_le1 | constructor]).
  pose proof (rndK_iterC [phi_ x] HH kr _ _ _ HR0) as HI.
  destruct (cert_exA (fun sf => exists hf wf, OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P eb)
    P rho gbc c Yd 2 kr ur wJ h0 W0 2 (3 :: 3 :: 3 :: stk (dg (x :: v')) ++ [3])%nat) as (ct & sf' & inc & E & hf' & wf' & E1 & E2); try assumption.
  - clear;lia.
  - unfold wJ. exact (psweepF (x :: v') Hn).
  - repeat (constructor; [(clear;lia)|]). apply Forall_app. split; [apply stk_ge2 | repeat constructor].
  - rewrite resume2F, (head2F x v' Hn). unfold h0. rewrite Nat2N.id. exact HI.
  - clear - Hur;lia.
  - exists cs, fin, sf. split; [exact Ec|]. exists hf, wf. split; assumption.
  - exists ct, sf', inc, hf', wf'. split; [exact E|]. split; assumption.
Qed.
End lin3e31_child.

Module lin3e272_landing.
Import lin3r_round lin3t_round lin3k_phi lin3s7_blk lin3e31_child lin3d31_child lin3e19_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma frozen_sweep v : NF v ->
 lin3s_frame.psweep [3] (enc (dg (v++[pB;pDp]) ++ [0])) =
 Some (2::2::3::4::3::stk (dg v)++[3]).
Proof.
 intro H. rewrite dg_app. cbn [dg pdig app]. rewrite <-app_assoc.
 rewrite enc_app,(psweep_01app _ _ _ (dg_le1 v H)). reflexivity.
Qed.
Lemma frozen_turn v : NF v ->
 roundT (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 1) 2 ++ 3::4::3::stk (dg v)++[3]) [Tp]) tE =
 Some (enc (2::dg (v++[pC;pA])++[0;1]),tE,0).
Proof.
 intro H. cbn [keyE lin3c9_glue.c7toks app].
 assert (E:3::2::2::3::4::3::stk (dg v)++[3]=stk (1::dg v++[1;2;1;0;0;1])).
 { unfold stk. cbn [map rev]. rewrite map_app,rev_app_distr. reflexivity. }
 rewrite E. pose proof (walk_stk (1::dg v++[1;2;1;0;0;1]) [Tp] ltac:(discriminate) eq_refl) as W.
 rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r.
 change (enc (2::dg v++[1;2;1;0;0;1])) with (Tp::T1::enc (dg v++[1;2;1;0;0;1])).
 unfold roundT. rewrite enc_app.
 change [3] with (stk [1]). rewrite sw01 by exact (dg_le1 v H).
 cbn [app enc dt repeat sweepE Nat.leb Nat.sub].
 rewrite walk_stk by (try discriminate;reflexivity).
 rewrite dg_app,<-app_assoc. cbn [inc_head tl0 dg pdig app].
 rewrite !enc_app. reflexivity.
Qed.
End lin3e272_landing.
