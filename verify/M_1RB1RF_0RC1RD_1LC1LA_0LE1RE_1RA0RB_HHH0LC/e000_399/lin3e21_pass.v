From L3 Require lin3c9_glue.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3r13_psi lin3e13_turn lin3e16_child lin3e16_res lin3r14_win lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e17_word lin3e19_land lin3e19_head lin3e19_can lin3e19_cert.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition fR (b : nat) : ps := match b with O => pD | _ => pB end.
Definition chW (h : nat) (w : list ps) : list ps := rpf f0 h w.
Definition chB (h : nat) (w : list ps) : list ps := rpf fR h w.
Lemma NF_fR v b : NF (rpf fR b v).
Proof. rewrite rpf_split. apply NF_app. split; [apply NF_rpu|]. constructor; [destruct (lastb b v); reflexivity|constructor]. Qed.
Lemma rnd_chW h w : NF w -> (h <= 1)%nat -> rnd (chW h w) = (chB h w, false, true).
Proof.
  intros Hn Hh. unfold chW, chB. rewrite !rpf_split. unfold rnd. apply (rndc_NF_nc _ (NF_rpu w h)).
  pose proof (lastb_le1 w h Hn Hh) as Hk. destruct (lastb h w) as [|[|k]]; [reflexivity|reflexivity|lia].
Qed.
Lemma Tv_fR v b : (b <= 1)%nat -> NF v -> Tv (rpf fR b v) + 4 = Tv (rpf f0 b v).
Proof.
  intros Hb Hn. rewrite !rpf_split, !Tv_app. cbn [length Tv].
  pose proof (lastb_le1 v b Hn Hb) as H. destruct (lastb b v) as [|[|k]]; [| |lia]; cbn; lia.
Qed.
Lemma chB_length h w : length (chB h w) = S (length w).
Proof. apply rpf_length. Qed.
Definition s0N (P : nat) : N := 2 * LpN P - 2.
Theorem pass_num P (g Y : N) : (1 <= P)%nat -> 1 <= g ->
  (Z.of_N Y = psi (FO P tE) (s0N P) - Z.of_N g + (4 * Z.of_nat P + 9))%Z ->
  Y mod 4 = 0 -> Y < 2 * p4 (S P) -> okW (lowW Y P) ->
  let h := hOf P Y in let w := lowW Y P in let s' := valW w + offO P h in
  s' <= s0N P /\ (h = 0 \/ h = 1) /\
  PassOK P (N.to_nat g) (3 + (3 * N.to_nat (s0N P - s') + 2)) (chW (N.to_nat h) w).
Proof.
  intros HP Hg EY H4 Hlt Hok h w s'.
  destruct (dec_val P Y H4 Hlt) as [Hh ETv]. fold h in Hh, ETv. fold w in ETv.
  pose proof (NF_lowW Y P) as Hn. fold w in Hn. pose proof (lowW_length Y P) as Hl. fold w in Hl.
  assert (Hv : 1 <= valW w).
  { apply valW_NF_pos; [exact Hn|]. intro E. rewrite E in Hl. cbn in Hl. lia. }
  assert (HS : OSt P h w s').
  { unfold OSt. split; [exact Hh|]. split; [exact Hok|]. split; [apply fzl_NF; exact Hn|]. split; [exact Hl|].
    split; [exact HP|]. split; [exact Hv|reflexivity]. }
  destruct (OSt_facts _ _ _ _ HS) as (Hs2 & _ & _ & _ & _ & Hphi & Hpsi).
  rewrite (nfrz_NF _ Hn) in Hpsi.
  assert (HsL : s0N P <= 2 * LpN P) by (unfold s0N; lia).
  assert (Epsi : (psi (FO P tE) s' = psi (FO P tE) (s0N P) - Z.of_N g)%Z) by lia.
  destruct (OSt_land P (s0N P) h w s' g HsL HS Hg Epsi) as [Hle Hu].
  split; [exact Hle|]. split; [exact Hh|].
  assert (Hh1 : (N.to_nat h <= 1)%nat) by lia.
  set (hn := N.to_nat h) in *.
  assert (HD : Forall (fun x => (x <= 1)%nat) (hn :: dg w)) by (constructor; [exact Hh1 | apply dg_le1; exact Hn]).
  destruct (stk (hn :: dg w)) as [|s K'] eqn:Est.
  { apply (f_equal (@length nat)) in Est. unfold stk in Est. rewrite length_rev, length_map in Est. cbn in Est. lia. }
  unfold PassOK. exists (s0N P - s'), 0%nat, (enc (hn :: dg w ++ [0%nat])), s, (K' ++ [3%nat]).
  split; [fold (s0N P); lia|]. split; [lia|]. split; [fold (s0N P); rewrite Hu; lia|].
  split.
  { fold (s0N P). replace (s0N P - (s0N P - s')) with s' by lia. rewrite Hphi. reflexivity. }
  split.
  { change (hn :: dg w ++ [0%nat]) with ((hn :: dg w) ++ [0%nat]).
    rewrite psweep_01 by (apply Forall_app; split; [exact HD | repeat constructor]).
    rewrite stk_snoc, Est. reflexivity. }
  split; [|reflexivity].
  cbn [lin3d31_child.keyE lin3c9_glue.c7toks app].
  unfold chK, chD, chW. rewrite (dg_rp w hn Hn Hh1).
  replace (1%nat :: (hn :: dg w ++ [0%nat]) ++ [0%nat]) with ((1%nat :: hn :: dg w) ++ [0%nat; 0%nat])
    by (cbn [app]; rewrite <- app_assoc; reflexivity).
  replace ((1%nat :: hn :: dg w) ++ [0%nat; 0%nat]) with (((1%nat :: hn :: dg w) ++ [0%nat]) ++ [0%nat])
    by (rewrite <- app_assoc; reflexivity).
  rewrite !stk_snoc.
  change (1%nat :: hn :: dg w) with ([1%nat] ++ (hn :: dg w)).
  unfold stk in *. rewrite map_app, rev_app_distr, Est. reflexivity.
Qed.
Theorem chunk_num P (Y : N) : (1 <= P)%nat -> Y mod 4 = 0 -> Y < 2 * p4 (S P) ->
  let h := N.to_nat (hOf P Y) in let w := lowW Y P in let B := chB h w in
  rnd (chW h w) = (B, false, true) /\ NF B /\ length B = S P /\ Tv B + 2 * Y + 8 = 4 * p4 (S P) /\
  (okW B -> B = blk (S P) (N.to_nat (valW B)) /\ (N.to_nat (valW B) < Lp (S P))%nat /\
            cE (S P) (valW B) = (Z.of_N (sD B) + 4 * Z.of_nat P + 12)%Z /\
            (3 * Z.of_N (valW B) = Z.of_N (Tv B) + Z.of_N (sD B))%Z).
Proof.
  intros HP H4 Hlt h w B.
  destruct (dec_val P Y H4 Hlt) as [Hh ETv]. fold w in ETv.
  pose proof (NF_lowW Y P) as Hn. fold w in Hn. pose proof (lowW_length Y P) as Hl. fold w in Hl.
  assert (Hh1 : (h <= 1)%nat) by (unfold h; lia).
  split; [apply rnd_chW; assumption|]. split; [apply NF_fR|]. split; [unfold B; rewrite chB_length, Hl; reflexivity|].
  split.
  { pose proof (Tv_fR w h Hh1 Hn) as T1. pose proof (Tv_rp w h Hn Hh1) as T2. rewrite Hl in T2.
    unfold B, chB. unfold hvO in ETv. fold (p4 (S P)) in ETv.
    assert (Eh : N.of_nat h = hOf P Y) by (unfold h; lia). rewrite Eh in T2.
    set (Q := p4 (S P)) in *. clearbody Q. destruct Hh as [Hh|Hh]; rewrite Hh in *; lia. }
  intro Hok. destruct (okW_blk B Hok) as [Hv Hb].
  assert (LB : length B = S P) by (unfold B; rewrite chB_length, Hl; reflexivity). rewrite LB in Hv, Hb.
  pose proof (T_rel B) as TR.
  split; [rewrite <- blkN_eq, N2Nat.id; symmetry; exact Hb|].
  split; [rewrite LpN_eq in Hv; lia|].
  assert (HE : ESt (S P) B (valW B)).
  { unfold ESt. split; [exact Hok|]. split; [apply fzl_NF, NF_fR|]. split; [exact LB|]. split; [lia|reflexivity]. }
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi).
  assert (Z0 : nfrz B = 0) by (apply nfrz_NF, NF_fR). rewrite Z0 in Hpsi.
  rewrite psiE_cells in Hpsi. split; lia.
Qed.
Definition WRof (w : list ps) : list ps := match w with x :: v => rpf fR (plo x) v | [] => [] end.
Lemma okW_WR Y n j h : (1 <= j)%nat -> (j <= n)%nat -> w0okB (WRof (lowW Y j)) = true -> 4 * N.of_nat (S n) + 7 <= p4 j ->
  okW (chB h (lowW Y n)).
Proof.
  intros Hj Hjn Hb Hs.
  destruct (lowW_hi (n - j) j Y) as [u Eu]. replace (n - j + j)%nat with n in Eu by lia.
  destruct j as [|m]; [lia|]. rewrite lowW_S in Eu, Hb.
  set (y := pairOf ((Y / p4 (S m)) mod 4)) in *. set (v2 := lowW Y m) in *.
  assert (EB : chB h (lowW Y n) = rpu h (u ++ [y]) ++ WRof (y :: v2)).
  { unfold chB. rewrite Eu. replace (u ++ y :: v2) with ((u ++ [y]) ++ v2) by (rewrite <- app_assoc; reflexivity).
    rewrite rpf_app, lastb_snoc. reflexivity. }
  rewrite EB.
  destruct (WRof (y :: v2)) as [|z r] eqn:EW; [discriminate|]. cbn [w0okB] in Hb. apply andb_prop in Hb as [Hz Hok].
  assert (NFw : NF (rpu h (u ++ [y]) ++ z :: r)) by (rewrite <- EW; apply NF_app; split; [apply NF_rpu | apply NF_fR]).
  apply okW_crit.
  - exact NFw.
  - exact (okb_ok _ Hok).
  - intro E. subst z. discriminate.
  - assert (Lr : S (length r) = S m).
    { pose proof (f_equal (@length ps) EW) as L. cbn [WRof length] in L. rewrite rpf_length in L. unfold v2 in L.
      rewrite lowW_length in L. lia. }
    rewrite Lr.
    pose proof (sD_NF_bnd _ NFw) as B.
    assert (LL : length (rpu h (u ++ [y]) ++ z :: r) = S n).
    { rewrite <- EB. rewrite chB_length, lowW_length. reflexivity. }
    rewrite LL in B. lia.
Qed.
Definition passB (P j : nat) (y : N) : bool :=
  (y mod 4 =? 0) && Nat.leb 1 j && Nat.leb j P && (4 * N.of_nat (S P) + 7 <=? p4 j)
  && negb ((y / p4 j) mod 4 =? 3) && okb (lowW y j) && w0okB (WRof (lowW y j)).
Theorem pass_win P j (g Y : N) : (1 <= P)%nat -> 1 <= g ->
  (Z.of_N Y = psi (FO P tE) (s0N P) - Z.of_N g + (4 * Z.of_nat P + 9))%Z ->
  Y < 2 * p4 (S P) -> passB P j (Y mod p4 (S j)) = true ->
  let h := hOf P Y in let w := lowW Y P in let s' := valW w + offO P h in let B := chB (N.to_nat h) w in
  s' <= s0N P /\
  PassOK P (N.to_nat g) (3 + (3 * N.to_nat (s0N P - s') + 2)) (chW (N.to_nat h) w) /\
  rnd (chW (N.to_nat h) w) = (B, false, true) /\ Tv B + 2 * Y + 8 = 4 * p4 (S P) /\
  B = blk (S P) (N.to_nat (valW B)) /\ (N.to_nat (valW B) < Lp (S P))%nat /\
  cE (S P) (valW B) = (Z.of_N (sD B) + 4 * Z.of_nat P + 12)%Z /\
  (3 * Z.of_N (valW B) = Z.of_N (Tv B) + Z.of_N (sD B))%Z.
Proof.
  intros HP Hg EY Hlt HW h w s' B. unfold passB in HW.
  repeat (apply andb_prop in HW as [HW ?]).
  match goal with
  | H1 : w0okB _ = true, H2 : okb _ = true, H3 : negb _ = true, H4 : (_ <=? p4 j) = true, H5 : Nat.leb j P = true,
    H6 : Nat.leb 1 j = true |- _ => rename H1 into WR, H2 into WY, H3 into DY, H4 into Hs, H5 into HjP, H6 into Hj1
  end.
  apply N.eqb_eq in HW. apply Nat.leb_le in Hj1, HjP. apply N.leb_le in Hs. apply negb_true_iff, N.eqb_neq in DY.
  rewrite mod4_low in HW.
  rewrite <- lin3r20_jumpc.lowW_mod in WY, WR. rewrite (digit_mod Y j (S j) (Nat.lt_succ_diag_r j)) in DY.
  assert (Hs4 : 4 * N.of_nat P + 7 <= p4 j) by (clear - Hs; lia).
  assert (HokJ : okW (lowW Y P)) by (apply (okW_low Y P j Hj1 HjP DY (okb_ok _ WY) Hs4)).
  destruct (pass_num P g Y HP Hg EY HW Hlt HokJ) as (H1 & _ & H2). fold h w s' in H1, H2.
  destruct (chunk_num P Y HP HW Hlt) as (C1 & _ & _ & C4 & C5). fold h w in C1, C4, C5. fold B in C1, C4, C5.
  pose proof (okW_WR Y P j (N.to_nat h) Hj1 HjP WR Hs) as HokB. fold w in HokB. fold B in HokB.
  destruct (C5 HokB) as (D1 & D2 & D3 & D4).
  repeat split; assumption.
Qed.
Lemma passB_mod4 P j Y : passB P j (Y mod p4 (S j)) = true -> Y mod 4 = 0.
Proof.
  unfold passB. intro HW. repeat (apply andb_prop in HW as [HW _]). apply N.eqb_eq in HW. rewrite mod4_low in HW. exact HW.
Qed.
Lemma chB_low P Y : (1 <= P)%nat -> Y mod 4 = 0 -> Y < 2 * p4 (S P) ->
  chB (N.to_nat (hOf P Y)) (lowW Y P) = lowW (4 * p4 (S P) - 8 - 2 * Y) (S P).
Proof.
  intros HP H4 Hlt. destruct (chunk_num P Y HP H4 Hlt) as (_ & Hn & Hl & ET & _).
  set (B := chB (N.to_nat (hOf P Y)) (lowW Y P)) in *.
  replace (4 * p4 (S P) - 8 - 2 * Y) with (Tv ([] ++ B)) by (cbn [app]; lia).
  symmetry. apply lowW_eq; assumption.
Qed.
