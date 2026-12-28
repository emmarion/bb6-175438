(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue c5_to_m1_frame d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 e9_to_e16_pi
 r_to_t_count s_frame_to_shed.
From L3 Require lin3e16_child lin3e17_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e19_head.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e17_word.
Local Open Scope nat_scope.
Lemma psweep_01 D : forall L, Forall (fun x => x <= 1) D -> lin3s_frame.psweep L (enc D) = Some (stk D ++ L).
Proof.
  induction D as [|d D IH] using rev_ind; intros L H; [reflexivity|].
  apply Forall_app in H as [HD Hd]. inversion Hd as [|? ? Hd1 _]; subst.
  rewrite enc_app, stk_snoc. revert L. clear IH Hd.
  induction D as [|e D IH]; intro L.
  - cbn [enc app]. destruct d as [|[|d]]; [reflexivity|reflexivity|lia].
  - inversion HD as [|? ? He HD']; subst. cbn [enc app]. unfold stk in *. cbn [map rev].
    destruct e as [|[|e]]; [| |lia]; cbn [dt repeat app lin3s_frame.psweep]; rewrite (IH HD'), <- !app_assoc; reflexivity.
Qed.
Lemma walk_wfold K : forall W Y, walk K W = Some Y -> lin3d23_casc.wfold K W = Y.
Proof.
  induction K as [|t K IH]; intros W Y H; cbn [walk] in H.
  - injection H as <-. reflexivity.
  - destruct ((2 <=? t) && nz W)%bool; [|discriminate]. exact (IH _ _ H).
Qed.
Lemma stk_ge2 D : Forall (le 2) (stk D).
Proof. unfold stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & _). lia. Qed.
Lemma dg_le1 w : NF w -> Forall (fun x => x <= 1) (dg w).
Proof.
  induction 1 as [|x w Hx _ IH]; [constructor|]. cbn [dg].
  destruct x; cbn in Hx; try discriminate; cbn [pdig app]; repeat constructor; try lia; exact IH.
Qed.
Lemma resume0 w s K : NF w -> lin3s_frame.psweep [3] (enc (dg w ++ [0])) = Some (2 :: s :: K) ->
  Forall (le 2) (s :: K) /\
  lin3d23_casc.wfold (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ K) [Tp] = enc (2 :: dg w ++ [0; 0]).
Proof.
  intros Hn H.
  rewrite psweep_01 in H by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
  rewrite stk_snoc in H. cbn [Nat.add app] in H. injection H as E.
  split.
  { rewrite <- E. apply Forall_app. split; [apply stk_ge2 | repeat constructor]. }
  cbn [lin3d31_child.keyE lin3c9_glue.c7toks app].
  assert (ES : 2 :: 2 :: s :: K = stk (1 :: dg w ++ [0; 0])).
  { unfold stk in *. cbn [map rev]. rewrite map_app, rev_app_distr. cbn [map rev app Nat.add].
    rewrite E. reflexivity. }
  rewrite ES.
  pose proof (walk_stk (1 :: dg w ++ [0; 0]) [Tp] ltac:(discriminate) eq_refl) as W.
  rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r. reflexivity.
Qed.
Definition mk (b a : nat) : ps := match b, a with O, O => pC | O, _ => pD | _, O => pA | _, _ => pB end.
Fixpoint rpf (f : nat -> ps) (b : nat) (v : list ps) : list ps :=
  match v with [] => [f b] | y :: v' => mk b (phi_ y) :: rpf f (plo y) v' end.
Fixpoint rpu (b : nat) (v : list ps) : list ps :=
  match v with [] => [] | y :: v' => mk b (phi_ y) :: rpu (plo y) v' end.
Fixpoint lastb (b : nat) (v : list ps) : nat := match v with [] => b | y :: v' => lastb (plo y) v' end.
Definition f0 (b : nat) : ps := mk b 0.
Definition fK (b : nat) : ps := match b with O => pC | _ => pB end.
Lemma rpf_split f v : forall b, rpf f b v = rpu b v ++ [f (lastb b v)].
Proof. induction v as [|y v IH]; intro b; [reflexivity|]. cbn [rpf rpu lastb app]. rewrite IH. reflexivity. Qed.
Lemma rpu_length v : forall b, length (rpu b v) = length v.
Proof. induction v as [|y v IH]; intro b; [reflexivity|]. cbn [rpu length]. rewrite IH. reflexivity. Qed.
Lemma rpf_length f v b : length (rpf f b v) = S (length v).
Proof. rewrite rpf_split, length_app, rpu_length. cbn. lia. Qed.
Lemma mk_nfz b a : nfz (mk b a) = true.
Proof. destruct b, a; reflexivity. Qed.
Lemma NF_rpu v : forall b, NF (rpu b v).
Proof. induction v as [|y v IH]; intro b; [constructor|]. cbn [rpu]. constructor; [apply mk_nfz | apply IH]. Qed.
Lemma lastb_le1 v : forall b, NF v -> b <= 1 -> lastb b v <= 1.
Proof.
  induction v as [|y v IH]; intros b Hn Hb; [exact Hb|]. inversion Hn as [|? ? Hy Hv]; subst. cbn [lastb].
  apply IH; [exact Hv|]. destruct y; cbn in Hy; try discriminate; cbn; lia.
Qed.
Lemma plo_le1 y : nfz y = true -> plo y <= 1.
Proof. destruct y; cbn; intro H; try discriminate; lia. Qed.
Lemma pdig_mk b a : b <= 1 -> a <= 1 -> pdig (mk b a) = [b; a].
Proof. intros Hb Ha. destruct b as [|[|b]], a as [|[|a]]; try lia; reflexivity. Qed.
Lemma phi_le1 y : phi_ y <= 1.
Proof. destruct y; cbn; lia. Qed.
Lemma dg_rp v : forall b, NF v -> b <= 1 -> dg (rpf f0 b v) = b :: dg v ++ [0].
Proof.
  induction v as [|y v IH]; intros b Hn Hb.
  - cbn [rpf dg]. unfold f0. rewrite pdig_mk by lia. reflexivity.
  - inversion Hn as [|? ? Hy Hv]; subst. cbn [rpf dg].
    rewrite pdig_mk by (try exact Hb; apply phi_le1). rewrite (IH _ Hv (plo_le1 y Hy)), pdig_hl. reflexivity.
Qed.
Local Open Scope N_scope.
Lemma tdg_mk b a : (b <= 1)%nat -> (a <= 1)%nat -> tdg (mk b a) + N.of_nat a = 2 * N.of_nat b + 1.
Proof. intros Hb Ha. destruct b as [|[|b]], a as [|[|a]]; try lia; reflexivity. Qed.
Lemma tdg_pl y : nfz y = true -> tdg y + N.of_nat (plo y) = 2 * N.of_nat (phi_ y) + 1.
Proof. destruct y; cbn; intro H; try discriminate; reflexivity. Qed.
Theorem Tv_rp v : forall b, NF v -> (b <= 1)%nat ->
  Tv (rpf f0 b v) + 2 * Tv v + 4 = (2 * N.of_nat b + 2) * 4 ^ N.of_nat (S (length v)).
Proof.
  induction v as [|y v IH]; intros b Hn Hb.
  - destruct b as [|[|b]]; [reflexivity|reflexivity|lia].
  - inversion Hn as [|? ? Hy Hv]; subst. cbn [rpf Tv]. rewrite rpf_length. cbn [length].
    pose proof (IH _ Hv (plo_le1 y Hy)) as E. pose proof (tdg_mk b (phi_ y) Hb (phi_le1 y)) as E1.
    pose proof (tdg_pl y Hy) as E2. rewrite (pow4_S (S (length v))).
    nia.
Qed.
Lemma Tv_fK v b : (b <= 1)%nat -> NF v -> Tv (rpf fK b v) + 4 * N.of_nat (lastb b v) = Tv (rpf f0 b v).
Proof.
  intros Hb Hn. rewrite !rpf_split, !Tv_app. cbn [length Tv].
  pose proof (lastb_le1 v b Hn Hb) as H. destruct (lastb b v) as [|[|k]]; [| |lia]; cbn; lia.
Qed.
Lemma NF_fK v b : NF (rpf fK b v).
Proof. rewrite rpf_split. apply NF_app. split; [apply NF_rpu|]. constructor; [destruct (lastb b v); reflexivity|constructor]. Qed.
Local Close Scope N_scope.
Theorem head_round x v : NF (x :: v) ->
  let W0 := rpf fK (plo x) v in let k := lastb (plo x) v in
  enc (2 :: dg (x :: v) ++ [0; 0]) = enc ((2 :: [phi_ x]) ++ dg (rpf f0 (plo x) v) ++ [0]) /\
  iterC k (enc (2 :: dg (x :: v) ++ [0; 0])) tE = Some (enc ((2 :: [phi_ x]) ++ dg W0 ++ [0]), tE, (4 * k)%nat) /\
  (k <= 1)%nat.
Proof.
  intro Hn. inversion Hn as [|? ? Hx Hv]; subst. cbv zeta.
  pose proof (lastb_le1 v (plo x) Hv (plo_le1 x Hx)) as Hk.
  assert (E0 : (2 :: dg (x :: v) ++ [0; 0])%nat = ((2 :: [phi_ x]) ++ dg (rpf f0 (plo x) v) ++ [0])%nat).
  { rewrite (dg_rp v _ Hv (plo_le1 x Hx)). cbn [dg]. rewrite pdig_hl. cbn [app]. rewrite <- !app_assoc. reflexivity. }
  split; [rewrite E0; reflexivity|]. split; [|exact Hk].
  rewrite E0. rewrite !rpf_split.
  destruct (lastb (plo x) v) as [|[|k]]; [| |lia].
  - cbn [iterC f0 fK mk]. reflexivity.
  - cbn [iterC f0 fK mk].
    pose proof (bridge [phi_ x] (rpu (plo x) v ++ [pA]) tE ltac:(constructor; [apply phi_le1|constructor])
                  (or_introl eq_refl)) as B.
    assert (R : rnd (rpu (plo x) v ++ [pA]) = (rpu (plo x) v ++ [pB], false, true)).
    { unfold rnd. apply (rndc_NF_nc _ (NF_rpu v _)). reflexivity. }
    rewrite R in B. cbn [addLast] in B. cbn [app] in B |- *. rewrite B. reflexivity.
Qed.
Lemma valW_NF_pos w : NF w -> w <> [] -> (1 <= valW w)%N.
Proof.
  intros H Hne. destruct w as [|x w]; [congruence|]. inversion H as [|? ? Hx _]; subst. cbn [valW].
  destruct x; cbn in Hx; try discriminate; cbn [offp]; lia.
Qed.
End lin3e19_head.

Module lin3e19_land.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r19_jump lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc lin3e0_fastphi.
Theorem land F s s' U : famOK F -> s <= maxSN F -> s' <= maxSN F -> 1 <= U ->
  (psi F s' = psi F s - Z.of_N U)%Z -> s' <= s /\ usedFN F s (s - s') = U.
Proof.
  intros HF Hs Hs' HU E.
  assert (H : s' <= s).
  { destruct (N.le_gt_cases s' s) as [H|H]; [exact H|exfalso].
    pose proof (psi_mono F s' (s' - s) HF Hs' ltac:(lia)) as M.
    replace (s' - (s' - s)) with s in M by lia. lia. }
  split; [exact H|].
  pose proof (used_psi F s (s - s') HF Hs ltac:(lia)) as U1. replace (s - (s - s')) with s' in U1 by lia. lia.
Qed.
Definition offO (P : nat) (h : N) : N := offR (FO P tE) h.
Definition hvO (P : nat) (h : N) : N := (1 - h) * 4 ^ N.of_nat (S P).
Definition OSt (P : nat) (h : N) (w : list ps) (s : N) : Prop :=
  (h = 0 \/ h = 1) /\ okW w /\ fzl w = true /\ length w = P /\ (1 <= P)%nat /\ 1 <= valW w /\ s = valW w + offO P h.
Lemma OSt_facts P h w s : OSt P h w s ->
  s <= 2 * LpN P /\ 1 <= s /\ hdF (FO P tE) s = h /\ rrF (FO P tE) s = valW w /\ blkN P (valW w) = w /\
  phiON P s = (2 :: N.to_nat h :: dg w ++ [0])%nat /\
  (psi (FO P tE) s = Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) + Z.of_N (hvO P h) - (4 * Z.of_nat P + 9))%Z.
Proof.
  intros (Hh & Hok & Hf & Hl & HP & H1 & ->).
  destruct (okW_blk w Hok) as [Hlt Hb]. rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (region_ok (FO P tE) h (valW w) HF Hlt H1 ltac:(discriminate) ltac:(intros _; exact Hh))
    as (R1 & R2 & R3 & R4).
  fold (offO P h) in R1, R2, R3, R4. cbn [maxSN] in R4.
  split; [exact R4|]. split; [lia|]. split; [exact R1|]. split; [exact R2|]. split; [exact Hb|].
  split.
  - unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq.
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (valW w + (LpN P + 1)) 0); [lia|].
      destruct (N.leb_spec (valW w + (LpN P + 1)) (LpN P)); [lia|].
      replace (valW w + (LpN P + 1) - LpN P - 1) with (valW w) by lia. rewrite Hb. reflexivity.
    + destruct (N.eqb_spec (valW w + 1) 0); [lia|]. destruct (N.leb_spec (valW w + 1) (LpN P)); [|lia].
      replace (valW w + 1 - 1) with (valW w) by lia. rewrite Hb. reflexivity.
  - rewrite (psi_fam_T (FO P tE) _ HF R4) by (rewrite R2; cbn [levF]; first [exact Hlt | rewrite Hb; exact Hf]).
    rewrite R1, R2, R3. cbn [levF baseF tlen tc length]. rewrite Hb.
    pose proof (LpN_q P) as HL. unfold hvO, offO, offR. cbn [isOdd levF].
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb]; lia.
Qed.
Lemma OSt_land P s h w s' U : s <= 2 * LpN P -> OSt P h w s' -> 1 <= U ->
  (psi (FO P tE) s' = psi (FO P tE) s - Z.of_N U)%Z -> s' <= s /\ usedFN (FO P tE) s (s - s') = U.
Proof.
  intros Hs HS HU E. destruct (OSt_facts _ _ _ _ HS) as (H1 & _).
  exact (land (FO P tE) s s' U (or_introl eq_refl) Hs H1 HU E).
Qed.
Definition ESt (P : nat) (w : list ps) (rho : N) : Prop :=
  okW w /\ fzl w = true /\ length w = P /\ (1 <= P)%nat /\ rho = valW w.
Lemma ESt_facts P w rho : ESt P w rho ->
  rho <= LpN P - 1 /\ phiEN P rho = (2 :: dg w ++ [0])%nat /\
  (psi (FE P tE) rho = Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) - (4 * Z.of_nat P + 8))%Z.
Proof.
  intros (Hok & Hf & Hl & HP & ->).
  destruct (okW_blk w Hok) as [Hlt Hb]. rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FE P tE)) by (left; reflexivity).
  split; [lia|]. split; [unfold phiEN; rewrite blkFast_eq, Hb; reflexivity|].
  rewrite (psi_fam_T (FE P tE) _ HF) by (cbn [maxSN rrF isOdd levF]; first [lia | rewrite Hb; exact Hf]).
  unfold offF. cbn [rrF hdF isOdd levF baseF tlen tc length]. rewrite Hb. lia.
Qed.
End lin3e19_land.

Module lin3e19_step.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc
 lin3e15_psi lin3e17_word lin3e19_land.
Lemma rts_eqb_refl X : rts_eqb X X = true.
Proof. induction X as [|x X IH]; [reflexivity|]. cbn [rts_eqb]. rewrite IH. destruct x; reflexivity. Qed.
Lemma snoc_word (h : nat) w : enc (2 :: h :: dg w ++ [0])%nat ++ dgt 2 ++ [T0] = enc (2 :: h :: dg (w ++ [pDp]) ++ [0])%nat.
Proof.
  rewrite dg_app. cbn [dg pdig app].
  change (2 :: h :: dg w ++ [0])%nat with (([2; h] ++ dg w) ++ [0])%nat.
  change (2 :: h :: (dg w ++ [0; 2]) ++ [0])%nat with ([2; h] ++ (dg w ++ [0; 2]) ++ [0])%nat.
  rewrite !enc_app, <- !app_assoc. reflexivity.
Qed.
Lemma valW_pos1 x v : nfz x = true -> 1 <= valW (x :: v).
Proof. intro Hx. cbn [valW]. destruct x; cbn in Hx; try discriminate; cbn [offp]; lia. Qed.
Lemma OSt_NF P h w : NF w -> okW w -> length w = P -> (1 <= P)%nat -> (h = 0 \/ h = 1) -> OSt P h w (valW w + offO P h).
Proof.
  intros Hn Hok Hl HP Hh. unfold OSt. repeat split; try assumption; [apply fzl_NF; exact Hn|].
  destruct w as [|x w]; [cbn in Hl; lia|]. inversion Hn; subst. apply valW_pos1. assumption.
Qed.
Lemma OSt_snoc P h w : NF w -> okW w -> length w = P -> (1 <= P)%nat -> (h = 0 \/ h = 1) ->
  OSt (S P) h (w ++ [pDp]) (valW (w ++ [pDp]) + offO (S P) h).
Proof.
  intros Hn Hok Hl HP Hh. unfold OSt. split; [exact Hh|]. split; [apply snoc_ok; auto|].
  split; [apply fzl_Dp; exact Hn|]. split; [rewrite length_app; cbn; lia|]. split; [lia|]. split; [|reflexivity].
  destruct w as [|x w]; [cbn in Hl; lia|]. inversion Hn; subst. cbn [app]. apply valW_pos1. assumption.
Qed.
Theorem stepb_ex P s h wb G H h' w' : OSt P h wb s -> NF w' -> okW w' -> length w' = P -> (h' = 0 \/ h' = 1) -> 3 <= G ->
  Tv w' + hvO P h' + G + 4 * nfrz wb = Tv wb + hvO P h + 2 ->
  let s' := valW w' + offO P h' in let s2 := valW (w' ++ [pDp]) + offO (S P) h' in
  stepb P s G H (s - s', 2%nat, 0%nat, S P, s2) = Some H /\ OSt (S P) h' (w' ++ [pDp]) s2.
Proof.
  intros HS Hn Hok Hl Hh HG E. cbv zeta.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & _ & _ & _ & _ & Hpsi).
  assert (HP : (1 <= P)%nat) by (destruct HS as (_ & _ & _ & _ & HP & _); exact HP).
  pose proof (OSt_NF P h' w' Hn Hok Hl HP Hh) as HS'.
  destruct (OSt_facts _ _ _ _ HS') as (Hs' & _ & _ & _ & _ & Hphi' & Hpsi').
  rewrite (nfrz_NF w' Hn) in Hpsi'.
  assert (Epsi : (psi (FO P tE) (valW w' + offO P h') = psi (FO P tE) s - Z.of_N (G - 2))%Z).
  { lia. }
  assert (HG2 : 1 <= G - 2) by lia.
  destruct (OSt_land P s h' w' _ (G - 2) Hs HS' HG2 Epsi) as [Hle Hu].
  pose proof (OSt_snoc P h' w' Hn Hok Hl HP Hh) as HS2.
  destruct (OSt_facts _ _ _ _ HS2) as (Hs2 & _ & _ & _ & _ & Hphi2 & _).
  split; [|exact HS2].
  set (s' := valW w' + offO P h') in *. set (s2 := valW (w' ++ [pDp]) + offO (S P) h') in *.
  unfold stepb.
  assert (B1 : ((s - s' <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s (s - s') + N.of_nat 2 =? G))%bool = true).
  { rewrite Hu. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | apply N.eqb_eq]; lia. }
  rewrite B1. cbn [iterC]. replace (s - (s - s')) with s' by lia.
  rewrite Hphi', snoc_word, <- Hphi2, rts_eqb_refl. cbn [andb].
  assert (B2 : (s2 <=? 2 * LpN (S P)) = true) by (apply N.leb_le; exact Hs2).
  rewrite B2. cbn [N.of_nat]. replace (0 <=? H) with true by (symmetry; apply N.leb_le; lia).
  cbn [andb]. rewrite N.sub_0_r. reflexivity.
Qed.
Lemma offp_rel x l l' c : nfz x = true -> 1 <= c -> 3 * l' + 1 = c * (3 * l + 1) -> offp x l' <= c * offp x l.
Proof. intros Hx Hc E. destruct x; cbn in Hx; try discriminate; cbn [offp]; nia. Qed.
Lemma xfer_len c u : forall v v' : list ps, 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  3 * LpN (length (u ++ v')) + 1 = c * (3 * LpN (length (u ++ v)) + 1).
Proof.
  induction u as [|x u IH]; intros v v' E; [exact E|]. cbn [app length]. rewrite !LpN_S.
  pose proof (IH v v' E). lia.
Qed.
Lemma valW_xfer c u : NF u -> forall v v', 1 <= c -> 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  valW v' <= c * valW v -> valW (u ++ v') <= c * valW (u ++ v).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v v' Hc E Hv; [exact Hv|]. cbn [app valW].
  pose proof (IH v v' Hc E Hv). pose proof (offp_rel x _ _ c Hx Hc (xfer_len c u v v' E)). lia.
Qed.
Theorem okW_xfer c u : NF u -> forall v v', 1 <= c -> 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  valW v' <= c * valW v -> okW (u ++ v) -> okW v' -> okW (u ++ v').
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v v' Hc E Hv Hok Hok'; [exact Hok'|]. cbn [app okW] in *.
  destruct Hok as [Hok1 Hok2]. split; [exact (IH v v' Hc E Hv Hok1 Hok')|].
  destruct x; cbn in Hx; try discriminate; try exact I.
  pose proof (valW_xfer c u Hu v v' Hc E Hv). pose proof (xfer_len c u v v' E). nia.
Qed.
Lemma okW_final u : NF u -> okW (u ++ [pB; pD; pDp]) -> okW (u ++ [pC; pA; pC; pA; pDp]).
Proof.
  intros Hu Hok. apply (okW_xfer 16 u Hu [pB; pD; pDp]); [lia|reflexivity|vm_compute; discriminate|exact Hok|].
  cbn. repeat split; lia.
Qed.
Lemma dead_word (h : nat) u :
  enc (2 :: h :: dg (u ++ [pB; pDp; pB]) ++ [0])%nat ++ dgt 2 ++ [T0; T1; T0] =
  enc ((2 :: [h]) ++ dg (u ++ [pB; pDp; pB; pDp; pD]) ++ [0])%nat.
Proof.
  rewrite !dg_app. cbn [dg pdig app].
  change (2 :: h :: (dg u ++ [1; 1; 0; 2; 1; 1]) ++ [0])%nat with ([2; h] ++ (dg u ++ [1; 1; 0; 2; 1; 1]) ++ [0])%nat.
  change (2 :: h :: (dg u ++ [1; 1; 0; 2; 1; 1; 0; 2; 0; 1]) ++ [0])%nat
    with ([2; h] ++ (dg u ++ [1; 1; 0; 2; 1; 1; 0; 2; 0; 1]) ++ [0])%nat.
  rewrite !enc_app, <- !app_assoc. reflexivity.
Qed.
Theorem finalb_ex P s h u : OSt P h (u ++ [pB; pD; pDp]) s -> NF u ->
  let sf := valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h in
  finalb P s 6 (1, 2%nat, 3%nat, S (S P), sf) = Some (S (S P), sf, 4%nat) /\
  OSt (S (S P)) h (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HS Hu. cbv zeta.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & Hhd & Hrr & Hblk & _ & _).
  destruct HS as (Hh & Hok & Hf & Hl & HP & Hv1 & Es).
  set (wb := u ++ [pB; pD; pDp]) in *. set (rr := valW wb) in *.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (okW_blk wb Hok) as [Hlt _]. rewrite Hl in Hlt. fold rr in Hlt.
  assert (Hs1' : rrF (FO P tE) (s - 1) = rr - 1 /\ hdF (FO P tE) (s - 1) = h).
  { rewrite Es. unfold rrF, hdF, offO, offR. cbn [isOdd levF]. pose proof (LpN_pos P).
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    - destruct (N.eqb_spec (rr + (LpN P + 1) - 1) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN P + 1) - 1) (LpN P)); [lia|]. split; lia.
    - destruct (N.eqb_spec (rr + 1 - 1) 0); [lia|]. destruct (N.leb_spec (rr + 1 - 1) (LpN P)); [|lia]. split; lia. }
  destruct Hs1' as [Hr1 Hh1].
  assert (U4 : usedFN (FO P tE) s 1 = 4).
  { apply (used_one_4 (FO P tE) s HF Hs); cbn [levF]; rewrite ?Hrr, ?Hblk; try lia; try assumption.
    unfold wb. change (u ++ [pB; pD; pDp]) with (u ++ [pB; pD] ++ [pDp]). rewrite app_assoc, lastP_app. discriminate. }
  assert (Hb1 : blkN P (rr - 1) = u ++ [pB; pDp; pB]).
  { pose proof (blkN_eq P (N.to_nat rr)) as B0. rewrite N2Nat.id, Hblk in B0.
    destruct (rnd_blk P (N.to_nat rr) ltac:(rewrite <- (Nat2N.id (Lp P)), <- LpN_eq; lia)) as [e R].
    rewrite <- B0 in R. unfold wb in R.
    assert (R' : rnd (u ++ [pB; pD; pDp]) = (u ++ [pB; pDp; pB], false, true)).
    { unfold rnd. apply (rndc_NF_nc u Hu). reflexivity. }
    rewrite R' in R. injection R as R _ _.
    pose proof (blkN_eq P (predw P (N.to_nat rr))) as B1. rewrite <- R in B1.
    unfold predw in B1. destruct (Nat.eqb_spec (N.to_nat rr) 0) as [E0|_]; [lia|].
    replace (N.of_nat (N.to_nat rr - 1)) with (rr - 1) in B1 by lia. exact B1. }
  assert (Hphi1 : phiON P (s - 1) = (2 :: N.to_nat h :: dg (u ++ [pB; pDp; pB]) ++ [0])%nat).
  { rewrite Es. unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq. pose proof (LpN_pos P).
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    - destruct (N.eqb_spec (rr + (LpN P + 1) - 1) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN P + 1) - 1) (LpN P)); [lia|].
      replace (rr + (LpN P + 1) - 1 - LpN P - 1) with (rr - 1) by lia. rewrite Hb1. reflexivity.
    - destruct (N.eqb_spec (rr + 1 - 1) 0); [lia|]. destruct (N.leb_spec (rr + 1 - 1) (LpN P)); [|lia].
      replace (rr + 1 - 1 - 1) with (rr - 1) by lia. rewrite Hb1. reflexivity. }
  assert (Hu' : NF (u ++ [pC; pA; pC; pA])) by (apply NF_app; split; [exact Hu | repeat constructor]).
  assert (HSf : OSt (S (S P)) h (u ++ [pC; pA; pC; pA; pDp]) (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h)).
  { unfold OSt. split; [exact Hh|]. split; [apply okW_final; assumption|].
    split; [change (u ++ [pC; pA; pC; pA; pDp]) with (u ++ [pC; pA; pC; pA] ++ [pDp]); rewrite app_assoc; apply fzl_Dp; exact Hu'|].
    split; [unfold wb in Hl; rewrite length_app in *; cbn [length] in *; lia|]. split; [lia|]. split; [|reflexivity].
    pose proof (valW_app_ge u [pC; pA; pC; pA; pDp]). cbn [valW offp length] in *. cbn [LpN] in *. lia. }
  split; [|exact HSf].
  destruct (OSt_facts _ _ _ _ HSf) as (_ & _ & _ & _ & _ & Hphif & _).
  unfold finalb.
  assert (B1 : ((1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s 1 + N.of_nat 2 =? 6))%bool = true).
  { rewrite U4. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | reflexivity]; lia. }
  rewrite B1, Hphi1, dead_word.
  assert (HH : Forall (fun x => (x <= 1)%nat) [N.to_nat h]) by (constructor; [destruct Hh as [-> | ->]; cbn; lia | constructor]).
  assert (R1 : rnd (u ++ [pB; pDp; pB; pDp; pD]) = (u ++ [pBp; pA; pBp; pA; pDp], false, true))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  assert (R2 : rnd (u ++ [pBp; pA; pBp; pA; pDp]) = (u ++ [pC; pA; pBp; pA; pDp], false, false))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  assert (R3 : rnd (u ++ [pC; pA; pBp; pA; pDp]) = (u ++ [pC; pA; pC; pA; pDp], false, false))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  pose proof (fun w => bridge [N.to_nat h] w t1 HH (or_intror eq_refl)) as Br.
  cbn [app] in Br |- *. cbn [iterC].
  rewrite (Br (u ++ [pB; pDp; pB; pDp; pD])), R1. cbn [addLast app].
  rewrite (Br (u ++ [pBp; pA; pBp; pA; pDp])), R2. cbn [addLast app].
  rewrite (Br (u ++ [pC; pA; pBp; pA; pDp])), R3. cbn [addLast app].
  rewrite Hphif, rts_eqb_refl. reflexivity.
Qed.
End lin3e19_step.

Module lin3e19_chain.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc
 lin3e0_fastphi lin3e16_child lin3e19_land lin3e19_head lin3e19_step List Arith Lia NArith ZArith Bool ListNotations.
Local Open Scope N_scope.
Fixpoint ChOK (P : nat) (h : N) (wb : list ps) (G : N) (Hs : list N) : Prop :=
  match Hs with
  | H :: Hs' => exists h' w', NF w' /\ okW w' /\ length w' = P /\ (h' = 0 \/ h' = 1) /\ 3 <= G /\
        Tv w' + hvO P h' + G + 4 * nfrz wb = Tv wb + hvO P h + 2 /\ ChOK (S P) h' (w' ++ [pDp]) H Hs'
  | [] => G = 6 /\ exists u, NF u /\ wb = u ++ [pB; pD; pDp]
  end.
Theorem chain_exS Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf hf u, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (P + length Hs + 2) /\ NF u /\
                    OSt (P + length Hs + 2) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  induction Hs as [|H Hs IH]; intros P h wb s G HS HC.
  - destruct HC as (-> & u & Hu & ->).
    destruct (finalb_ex P s h u HS Hu) as [F HSf].
    destruct (OSt_facts _ _ _ _ HSf) as (Hsf & _).
    exists (@nil step), (1, 2%nat, 3%nat, S (S P), valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h),
      (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h), h, u.
    cbn [length chainb]. replace (P + 0 + 2)%nat with (S (S P)) by lia.
    split; [exact F|]. split; [exact Hsf|]. split; [exact Hu | exact HSf].
  - destruct HC as (h' & w' & Hn & Hok & Hl & Hh & HG & E & HC').
    destruct (stepb_ex P s h wb G H h' w' HS Hn Hok Hl Hh HG E) as [St HS2].
    destruct (IH _ _ _ _ _ HS2 HC') as (cs & fin & sf & hf & u & Ec & Hsf & Hu & HOf).
    exists ((s - (valW w' + offO P h'), 2%nat, 0%nat, S P, valW (w' ++ [pDp]) + offO (S P) h') :: cs), fin, sf, hf, u.
    cbn [length chainb]. rewrite St.
    replace (P + S (length Hs) + 2)%nat with (S P + length Hs + 2)%nat by lia.
    split; [exact Ec|]. split; [exact Hsf|]. split; [exact Hu | exact HOf].
Qed.
Theorem chain_ex Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (P + length Hs + 2).
Proof.
  intros P h wb s G HS HC. destruct (chain_exS Hs P h wb s G HS HC) as (cs & fin & sf & _ & _ & E & L & _). exists cs, fin, sf. split; assumption.
Qed.
Lemma forallb_le2 l : Forall (le 2) l -> forallb (Nat.leb 2) l = true.
Proof. intro H. apply forallb_forall. rewrite Forall_forall in H. intros x Hx. apply Nat.leb_le. exact (H x Hx). Qed.
(* The child certificate from its parts: cert_exS below, lin3e28_step.cert_exG, lin3e31_child.cert_F2 and the three tails of lin3zg_tail are instances.  Q: what one wants to know of the final state. *)
Theorem cert_exA (Q : N -> Prop) P rho gbc c Yd (gc kr ur : nat) wJ h0 W0 s K :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> (gc <= 3)%nat -> 1 + N.of_nat gc <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  okW wJ -> fzl wJ = true -> length wJ = S P ->
  (psi (FE (S P) tE) (valW wJ) = psi (FE (S P) tE) rho - Z.of_N (gbc - N.of_nat gc))%Z ->
  lin3s_frame.psweep [3%nat] (enc (dg wJ ++ [0])%nat) = Some (2 :: s :: K)%nat -> Forall (le 2) (s :: K) ->
  iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE =
     Some (enc ((2 :: [N.to_nat h0]) ++ dg W0 ++ [0])%nat, tE, ur) ->
  OSt (S P) h0 W0 (valW W0 + offO (S P) h0) ->
  N.of_nat ur <= 6 * LpN P ->
  (exists cs fin sf, chainb (S P) (valW W0 + offO (S P) h0) (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6]) cs fin =
                       Some ((2 * P + 3)%nat, sf, 4%nat) /\ Q sf) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ Q sf.
Proof.
  intros HP Hr Hgc Hg Ed EY Hok Hf Hl Epsi Eps HF Hhead HS0 Hur (cs & fin & sf & Ec & Hsf).
  assert (HE : ESt (S P) wJ (valW wJ)) by (unfold ESt; repeat split; try assumption; lia).
  destruct (ESt_facts _ _ _ HE) as (Hr' & Hphi & _).
  assert (HU : 1 <= gbc - N.of_nat gc) by lia.
  destruct (land (FE (S P) tE) rho (valW wJ) (gbc - N.of_nat gc) (or_introl eq_refl) Hr Hr' HU Epsi) as [Hle Hu].
  destruct (OSt_facts _ _ _ _ HS0) as (_ & _ & _ & _ & _ & Hphi0 & _).
  exists (rho - valW wJ, gc, kr, S P, valW W0 + offO (S P) h0, cs, fin), sf, (incOf cs fin kr (rho - valW wJ)).
  split; [|exact Hsf].
  unfold childChk.
  assert (B1 : (Nat.leb 2 P && (rho - valW wJ <=? rho) && (rho <=? LpN (S P) - 1) && Nat.leb gc 3 &&
                (usedFN (FE (S P) tE) rho (rho - valW wJ) + N.of_nat gc =? gbc))%bool = true).
  { rewrite Hu. repeat (apply andb_true_intro; split);
      [apply Nat.leb_le; (clear - HP;lia) | apply N.leb_le; (clear - HU Hr;lia) | apply N.leb_le; (clear - Hr;lia) | apply Nat.leb_le; (clear - Hgc;lia) | apply N.eqb_eq; (clear - HU;lia)]. }
  rewrite B1, Ed, EY. replace (rho - (rho - valW wJ)) with (valW wJ) by lia.
  rewrite Hphi. change (enc (2 :: dg wJ ++ [0])%nat) with (Tp :: T1 :: enc (dg wJ ++ [0])%nat).
  cbv iota beta. rewrite Eps, (forallb_le2 _ HF), Hhead, Hphi0. cbn [app]. rewrite rts_eqb_refl.
  assert (B2 : (N.of_nat ur <=? 6 * LpN P) = true) by (apply N.leb_le; exact Hur). rewrite B2. cbn [andb].
  rewrite Ec. reflexivity.
Qed.
Lemma psweep_ex w : NF w -> w <> [] -> exists s K, lin3s_frame.psweep [3%nat] (enc (dg w ++ [0])%nat) = Some (2 :: s :: K)%nat.
Proof.
  intros Hn He. rewrite psweep_01 by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
  rewrite stk_snoc. destruct w as [|x v]; [congruence|]. cbn [dg]. rewrite pdig_hl. cbn [app].
  change (phi_ x :: plo x :: dg v) with ([phi_ x] ++ (plo x :: dg v)).
  destruct (stk ([phi_ x] ++ plo x :: dg v)) as [|s K] eqn:E.
  - unfold stk in E. rewrite map_app, rev_app_distr in E. cbn [map rev] in E.
    apply app_eq_nil in E as [_ E]. discriminate.
  - exists s, (K ++ [3%nat]). reflexivity.
Qed.
Theorem cert_exS P rho gbc c Yd x v :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 1 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF (x :: v) -> okW (x :: v) -> length (x :: v) = S P ->
  (psi (FE (S P) tE) (valW (x :: v)) = psi (FE (S P) tE) rho - Z.of_N gbc)%Z ->
  okW (rpf fK (plo x) v) ->
  ChOK (S P) (N.of_nat (phi_ x)) (rpf fK (plo x) v) (6 * LpN P - 4 * N.of_nat (lastb (plo x) v)) (gapsN (P - 1) ++ [6]) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3) /\
  exists hf u, NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HP Hr Hg Ed EY Hn Hok Hl Epsi Hok0 HC. set (h0 := N.of_nat (phi_ x)) in *.
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (Hl0 : length (rpf fK (plo x) v) = S P) by (rewrite rpf_length; cbn [length] in Hl; lia).
  pose proof (OSt_NF (S P) h0 _ (NF_fK v (plo x)) Hok0 Hl0 ltac:(lia) Hh0) as HS0.
  destruct (chain_exS _ _ _ _ _ _ HS0 HC) as (cs & fin & sf & hf & u & Ec & Hsf & HuN & HOf).
  rewrite length_app, gapsN_len in Ec, Hsf, HOf. cbn [length] in Ec, Hsf, HOf.
  replace (S P + (P - 1 + 1) + 2)%nat with (2 * P + 3)%nat in Ec, Hsf, HOf by (clear - HP;lia).
  destruct (head_round x v Hn) as (_ & Hit & Hk).
  destruct (psweep_ex (x :: v) Hn ltac:(discriminate)) as (s & K & Eps). destruct (resume0 (x :: v) s K Hn Eps) as [HF Ew].
  apply (cert_exA (fun sf => sf <= 2 * LpN (2 * P + 3) /\ exists hf u, NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf)
    P rho gbc c Yd 0 (lastb (plo x) v) (4 * lastb (plo x) v) (x :: v) h0 (rpf fK (plo x) v) s K); try assumption.
  - lia.
  - apply fzl_NF. exact Hn.
  - cbn [N.of_nat]. rewrite N.sub_0_r. exact Epsi.
  - rewrite Ew. unfold h0. rewrite Nat2N.id. exact Hit.
  - pose proof (LpN_pos P). lia.
  - exists cs, fin, sf. replace (N.of_nat (4 * lastb (plo x) v)) with (4 * N.of_nat (lastb (plo x) v)) by lia.
    split; [exact Ec|]. split; [exact Hsf|]. exists hf, u. split; assumption.
Qed.
End lin3e19_chain.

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
  apply (lin3c5_res.iterC_add 1 k _ _ (enc (2 :: dg (x :: v) ++ [0] ++ [0])) tE 2).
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

Module lin3e28_step.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi
 lin3e19_land lin3e19_head lin3e19_step lin3e19_chain.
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

Module lin3e29_pass.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3r13_psi lin3s7_blk lin3r20_round
 lin3r20_jumpc lin3e15_psi lin3e19_land lin3e19_head List Arith Lia ZArith NArith Bool ListNotations.
Local Open Scope nat_scope.
Theorem passE Pe (rho k1 : N) gc W s K l0 n c V Yr R : (k1 <= rho)%N -> (rho <= LpN Pe - 1)%N -> gc <= 3 ->
  enc (phiEN Pe (rho - k1)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  cfgR l0 n (enc (phiEN Pe rho))
    (tc tE *> [S0]^^(N.to_nat (usedFN (FE Pe tE) rho k1) + gc) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R))
  -[tm]->+
  cfgR (ls l0 (lin3c9_glue.c7toks (keyE gc) s ++ K ++ [O; 3 + (3 * N.to_nat k1 + n)])) 2 Yr (tc tE *> R).
Proof.
  intros Hk Hr Hg HY HW Hd.
  destruct (phi_jump_N (FE Pe tE) rho k1 (usedFN (FE Pe tE) rho k1 + N.of_nat gc) l0 n
              (D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk
              ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (usedFN (FE Pe tE) rho k1 + N.of_nat gc - usedFN (FE Pe tE) rho k1)%N with (N.of_nat gc)
    in Hj by lia.
  rewrite Nat2N.id, HY in Hj.
  replace (N.to_nat (usedFN (FE Pe tE) rho k1 + N.of_nat gc))
    with (N.to_nat (usedFN (FE Pe tE) rho k1) + gc) in Hj by lia.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Hj)|].
  pose proof (lin3c2_coll7 (keyE gc) l0 (3 * N.to_nat k1 + n) W s K _ tE _ tE c R HW Hd) as Hc.
  rewrite keyE_T, keyE_g in Hc by exact Hg. rewrite frozen_ls' in Hc. exact Hc.
Qed.
Local Open Scope N_scope.
Theorem psiE_G Pe wE : okG wE -> length wE = Pe ->
  psi (FE Pe tE) (idx wE) = (Ev wE - (4 * Z.of_nat Pe + 8))%Z.
Proof.
  intros Hok Hl. destruct (okG_blk wE Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FE Pe tE)) by (left; reflexivity).
  rewrite (psi_fam_G (FE Pe tE) (idx wE) HF) by (cbn [maxSN rrF isOdd levF]; lia).
  unfold offF. cbn [rrF hdF isOdd levF baseF tlen tc length]. rewrite Hb. lia.
Qed.
Theorem pass_numE Pe (rho g Y : N) l0 (n : nat) c V Yr R : (1 <= Pe)%nat -> rho <= LpN Pe - 1 -> 1 <= g ->
  (Z.of_N Y = psi (FE Pe tE) rho - Z.of_N g + (4 * Z.of_nat Pe + 8))%Z ->
  Y mod 4 = 0 -> Y < 4 ^ N.of_nat (S Pe) -> okW (lowW Y Pe) ->
  dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  let w := lowW Y Pe in
  valW w <= rho /\ exists s K', stk (dg w) = s :: K' /\
  cfgR l0 n (enc (phiEN Pe rho)) (tc tE *> [S0]^^(N.to_nat g) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) -[tm]->+
  cfgR (ls l0 (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; (3 + (3 * N.to_nat (rho - valW w) + n))%nat])) 2 Yr
       (tc tE *> R).
Proof.
  intros HP Hr Hg EY H4 Hlt Hok Hd w.
  pose proof (NF_lowW Y Pe) as Hn. fold w in Hn. pose proof (lowW_length Y Pe) as Hl. fold w in Hl.
  assert (ETv : Tv w = Y).
  { pose proof (Tv_lowW Y Pe) as E. fold w in E. rewrite H4, (N.mod_small _ _ Hlt) in E. lia. }
  assert (HS : ESt Pe w (valW w)).
  { unfold ESt. split; [exact Hok|]. split; [apply fzl_NF; exact Hn|]. split; [exact Hl|]. split; [exact HP|reflexivity]. }
  destruct (ESt_facts _ _ _ HS) as (Hs1 & Hphi & Hpsi). rewrite (nfrz_NF _ Hn), ETv in Hpsi.
  assert (Epsi : (psi (FE Pe tE) (valW w) = psi (FE Pe tE) rho - Z.of_N g)%Z) by lia.
  destruct (land (FE Pe tE) rho (valW w) g (or_introl eq_refl) ltac:(cbn [maxSN]; lia) ltac:(cbn [maxSN]; lia) Hg Epsi)
    as [Hle Hu].
  split; [exact Hle|].
  assert (HD : Forall (fun x => (x <= 1)%nat) (dg w)) by (apply dg_le1; exact Hn).
  destruct (stk (dg w)) as [|s K'] eqn:Est.
  { apply (f_equal (@length nat)) in Est. unfold stk in Est. rewrite length_rev, length_map in Est.
    destruct w as [|x w']; [cbn in Hl; lia|]. cbn [dg] in Est. rewrite length_app in Est.
    destruct x; cbn in Est; (clear - Est;lia). }
  exists s, K'. split; [reflexivity|].
  pose proof (passE Pe rho (rho - valW w) 0 (enc (dg w ++ [0%nat])) s (K' ++ [3%nat]) l0 n c V Yr R
                ltac:(lia) Hr ltac:(lia)) as H.
  replace (rho - (rho - valW w)) with (valW w) in H by (clear - HP Hle Hr Hs1 w;lia). rewrite Hphi, Hu, Nat.add_0_r in H.
  apply H; [reflexivity | | exact Hd].
  rewrite psweep_01 by (apply Forall_app; split; [exact HD | repeat constructor]).
  rewrite stk_snoc, Est. reflexivity.
Qed.
End lin3e29_pass.
