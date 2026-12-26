From L3 Require lin3c9_glue lin3d23_casc lin3e1b_fastphi2 lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c3_marker lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e19_land lin3e19_head lin3e19_step lin3e19_chain.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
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
  intros HP Hr Hgc Hg Ed EY Hn Hok Hl Epsi Hhead Hh0 Hok0 Hf0 Hl0 Hv0 Hur (cs & fin & sf & Ec & Hsf).
  assert (HE : ESt (S P) wJ (valW wJ))
    by (unfold ESt; split; [exact Hok|]; split; [apply fzl_NF; exact Hn|]; split; [exact Hl|]; split; [lia|reflexivity]).
  destruct (ESt_facts _ _ _ HE) as (Hr' & Hphi & _).
  assert (HU : 1 <= gbc - N.of_nat gc) by lia.
  destruct (land (FE (S P) tE) rho (valW wJ) (gbc - N.of_nat gc) (or_introl eq_refl) Hr Hr' HU Epsi) as [Hle Hu].
  assert (HS0 : OSt (S P) h0 W0 (valW W0 + offO (S P) h0)).
  { unfold OSt. repeat split; try assumption. lia. }
  destruct (OSt_facts _ _ _ _ HS0) as (_ & _ & _ & _ & _ & Hphi0 & _).
  exists (rho - valW wJ, gc, kr, S P, valW W0 + offO (S P) h0, cs, fin), sf, (incOf cs fin kr (rho - valW wJ)).
  split; [|exact Hsf].
  unfold childChk.
  assert (B1 : (Nat.leb 2 P && (rho - valW wJ <=? rho) && (rho <=? LpN (S P) - 1) && Nat.leb gc 3 &&
                (usedFN (FE (S P) tE) rho (rho - valW wJ) + N.of_nat gc =? gbc))%bool = true).
  { rewrite Hu. repeat (apply andb_true_intro; split);
      [apply Nat.leb_le; lia | apply N.leb_le; lia | apply N.leb_le; lia | apply Nat.leb_le; lia | apply N.eqb_eq; lia]. }
  rewrite B1, Ed, EY. replace (rho - (rho - valW wJ)) with (valW wJ) by lia.
  rewrite Hphi. change (enc (2 :: dg wJ ++ [0])%nat) with (Tp :: T1 :: enc (dg wJ ++ [0])%nat).
  assert (Eps : exists s K, lin3s_frame.psweep [3%nat] (enc (dg wJ ++ [0])%nat) = Some (2 :: s :: K)%nat).
  { rewrite psweep_01 by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
    rewrite stk_snoc. destruct wJ as [|x v]; [cbn in Hl; discriminate|]. cbn [dg]. rewrite pdig_hl. cbn [app].
    change (phi_ x :: plo x :: dg v) with ([phi_ x] ++ (plo x :: dg v)).
    destruct (stk ([phi_ x] ++ plo x :: dg v)) as [|s K] eqn:E.
    - unfold stk in E. rewrite map_app, rev_app_distr in E. cbn [map rev] in E.
      apply app_eq_nil in E as [_ E]. discriminate.
    - exists s, (K ++ [3%nat]). reflexivity. }
  destruct Eps as (s & K & Eps). rewrite Eps.
  assert (HF : Forall (le 2) (s :: K)).
  { rewrite psweep_01 in Eps by (apply Forall_app; split; [apply dg_le1; exact Hn | repeat constructor]).
    injection Eps as E. assert (E2 : Forall (le 2) (2 :: s :: K)%nat).
    { rewrite <- E. apply Forall_app. split; [apply stk_ge2 | repeat constructor]. }
    exact (Forall_inv_tail E2). }
  rewrite (forallb_le2 _ HF), (Hhead s K Eps).
  rewrite Hphi0. destruct Hh0 as [-> | ->]; cbn [N.to_nat Pos.to_nat Pos.iter_op Nat.add app]; rewrite rts_eqb_refl;
    (assert (B2 : (N.of_nat ur <=? 6 * LpN P) = true) by (apply N.leb_le; exact Hur)); rewrite B2; cbn [andb];
    rewrite Ec; reflexivity.
Qed.
