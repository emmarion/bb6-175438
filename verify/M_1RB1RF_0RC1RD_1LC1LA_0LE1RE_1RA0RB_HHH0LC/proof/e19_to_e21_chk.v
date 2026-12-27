(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc
 e17_to_e19_step e19_chain_to_chain m1_to_m2_reent r13_to_s11_train.
From L3 Require lin3e19_cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e19_cycle.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e13_turn
 lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv lin3e18_cycle lin3e19_cert.
Section Reservoir.
Variables (P0 h : nat) (c : Z).
Variables (c1 kp kc : Z).
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Local Open Scope Z_scope.
Let F := FF P0.
Let cEc := debc P0.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : 30 * cr = 22185 * (30 * F - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc cEc 0.
Hypothesis Hres : (cr + 255 * c) mod mZ h = 0.
Hypothesis HU0 : 0 <= U16 P0.
Hypothesis HP0 : (2 <= P0)%nat.
Hypothesis Hdeb : debB P0 = true.
Definition qY (rhoa : nat) : Z := 87 * Z.of_nat rhoa + 6 * c1 - 2 * kc + kp + 8 * Z.of_nat Pb + 12.
Lemma chunk_Y Wa rhoa na Wb rhob nb :
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  2 * (psi (FE Pb tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat Pb + 8)) = qY rhoa.
Proof.
  intros (_ & _ & Ena & _) (_ & _ & _ & Ekc) Erb. fold Pb in Ekc.
  rewrite psiE_cells, Ekc, !nat_N_Z. unfold qY. lia.
Qed.
Theorem e19_cert k0 j Wa rhoa na Wb rhob nb :
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  0 <= qY rhoa -> qY rhoa <= 5 * 4 ^ Z.of_nat Pb ->
  winB Pb k0 j (Z.to_N (qY rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  exists ct sf inc, lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (S P, sf, 4%nat, inc, cEc) /\
                    (sf <= 2 * LpN (S P))%N.
Proof.
  intros Ha Hb Erb Hq0 Hq5 HWn.
  pose proof (chunk_Y _ _ _ _ _ _ Ha Hb Erb) as EY.
  destruct Hb as (_ & Hrb & _ & _). fold Pb in Hrb.
  destruct (debB_spec P0 Hdeb) as (Yd & Ed & EYd).
  set (Yz := psi (FE Pb tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat Pb + 8)) in *.
  assert (Eq2 : qY rhoa / 2 = Yz) by (rewrite <- EY, Z.mul_comm; apply Z.div_mul; lia).
  rewrite Eq2 in HWn.
  assert (HY0 : 0 <= Yz) by lia.
  replace (S P) with (2 * P0 + 3)%nat by (unfold P; lia).
  apply (cert_num P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) (debc P0) Yd (Z.to_N Yz) k0 j HP0); try assumption.
  - rewrite LpN_eq. unfold Pb in Hrb. clear - Hrb. lia.
  - clear. lia.
  - rewrite Z2N.id by exact HY0. reflexivity.
  - apply N2Z.inj_le. rewrite !N2Z.inj_mul, Z2N.id, N2Z.inj_pow, nat_N_Z by exact HY0. change (Z.of_N 2) with 2.
    change (Z.of_N 5) with 5. change (Z.of_N 4) with 4. fold Pb. clear - EY Hq5. lia.
Qed.
Theorem e19_cycle k0 j Wa rhoa na Wb rhob nb lb K0 Ke W0 r0 (rz : list Z) X0 Xs xm x0 :
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  Z.of_nat rhoa = 256 * x0 + 17 * c1 -> x0 = 256 * xm + 17 * c1 ->
  0 <= qY rhoa -> qY rhoa <= 5 * 4 ^ Z.of_nat Pb ->
  winB Pb k0 j (Z.to_N (qY rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  (2 <= X0)%N -> map (fun X => (X - 2)%N) Xs = gapsOf P rz -> rz <> [] ->
  TrG P h c cr rz -> 30 * hd 0 rz = R30 P0 c1 kp kc cEc xm -> 30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0 ->
  Z.of_N (RloN P) <= cr + hd 0 rz ->
  1021 ^ Z.of_nat (pred (length rz)) * (255 * (256 * hd 0 rz + cr) + cr)
    <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr) ->
  exists ct sf inc,
  lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (S P, sf, 4%nat, inc, cEc) /\
  (sf <= 2 * LpN (S P))%N /\
  let gz := Z.of_N X0 - 2 - 4 - Z.of_nat (usedF (FE Pb tE) rhoa rhoa) - Z.of_nat (cOv Pb) - Z.of_nat cEc - U16 P0 in
  let r' := gz - Z.of_N (bOf (S P) sf) in
  let g := Z.to_nat gz in
  let n0 := (N.to_nat inc + (3 + nb))%nat in
  let Gs := gapsOf P rz in
  let rz' := removelast (trR (KR P) r' (map lin3e9_inv.gz Gs)) in
  r' = 256 * hd 0 rz + cr /\ r' mod mZ h = c /\ hd 0 rz' = r' /\ 30 * r' = R30 P0 c1 kp kc cEc x0 /\
  30 * (Z.of_N (6 + 3 * sf + N.of_nat n0) - 6) = L30 P0 c1 kp kc (Z.of_nat rhoa) /\
  let '(Bs, s', n', Ge) := crossSt P sf (N.of_nat n0) (N.of_nat g) Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rz' /\ length rz' = length rz /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rz rz' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
    Z.of_N (6 + 3 * sf + N.of_nat n0) :: map (fun r => KR P + 6 - 3 * r)%Z rz' /\
  ((Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c)%Z /\
  match rev rz with [] => True | rl :: _ => vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl end /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
  cfgR (ls (ls lb K0) (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
       (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HKe HW0 Ha Hb Erb Era Ex0 Hq0 Hq5 HWn HX0 EXs Hrz HT E30 EL30 Hlo Hcap.
  destruct (e19_cert k0 j _ _ _ _ _ _ Ha Hb Erb Hq0 Hq5 HWn) as (ct & sf & inc & HC & Hsf).
  exists ct, sf, inc. split; [exact HC|]. split; [exact Hsf|].
  pose proof (e18_cycle P0 h c c1 kp kc cEc HL HW cr Hcr Hres HU0 Wa rhoa na Wb rhob nb ct sf inc lb K0 Ke W0 r0 rz X0 Xs xm x0
                HKe HW0 Ha Hb Erb Era Ex0 HC Hsf HX0 EXs Hrz HT E30 EL30 Hlo) as X.
  cbv zeta in X |- *. exact (X Hcap).
Qed.
End Reservoir.
End lin3e19_cycle.

Module lin3e21_pass.
Import lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3r13_psi lin3e13_turn lin3e16_child lin3e16_res lin3r14_win lin3s7_blk lin3s7_cells
 lin3r20_jumpc lin3e17_word lin3e19_land lin3e19_head lin3e19_can lin3e19_cert.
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
  split; [fold (s0N P); lia|]. split; [lia|]. split; [fold (s0N P); rewrite Hu; (clear;lia)|].
  split.
  { fold (s0N P). replace (s0N P - (s0N P - s')) with s' by (clear - HP Hle Hv h s' w;lia). rewrite Hphi. reflexivity. }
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
End lin3e21_pass.

Module lin3e21_res.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3r13_psi lin3e16_child lin3e16_res lin3s7_blk lin3e19_land lin3e19_can
 lin3e19_cert lin3e21_pass.
Local Open Scope N_scope.
Definition Cz (P : nat) : Z := (3 * Z.of_N (s0N P) - cO P (s0N P) + 4 * Z.of_nat P + 9)%Z.
Definition Cn (P : nat) : N := Z.to_N (Cz P).
Section Res.
Variables (P j : nat) (d G0 : N) (n : nat) (kc : Z).
Fixpoint gk (k : nat) : N := match k with O => G0 | S k' => 16 * gk k' + d end.
Definition Yk (k : nat) : N := Cn P - gk k.
Let M : N := p4 (S j).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HC : (0 <= Cz P)%Z.
Hypothesis HG0 : 1 <= G0.
Hypothesis Hdiv : (15 * G0 + d) mod M = 0.
Hypothesis Hmax : gk n <= Cn P.
Hypothesis Hlt : Cn P - G0 < 2 * p4 (S P).
Hypothesis Hwin : passB P j ((Cn P - G0) mod M) = true.
Set Default Proof Using "All".
Lemma gk_S k : gk k <= gk (S k).
Proof. cbn [gk]. lia. Qed.
Lemma gk_le k k' : (k <= k')%nat -> gk k <= gk k'.
Proof. induction 1 as [|k' _ IH]; [lia|]. pose proof (gk_S k'). lia. Qed.
Lemma gk_mod k : exists t u, gk k = G0 + t * M /\ 15 * gk k + d = u * M.
Proof.
  induction k as [|k (t & u & E1 & E2)].
  - pose proof (proj1 (N.Lcm0.mod_divide _ _) Hdiv) as [u Eu]. exists 0, u. cbn [gk]. split; [lia|exact Eu].
  - exists (t + u), (16 * u). cbn [gk]. split; (clear - E1 E2 HG0 HP Hdiv M;nia).
Qed.
Lemma sub_mod (x t : N) : t * M <= x -> (x - t * M) mod M = x mod M.
Proof.
  intro H. rewrite <- (N.Div0.mod_add (x - t * M) t M). f_equal. clear - H HG0 HP Hdiv M;lia.
Qed.
Lemma Yk_mod k : (k <= n)%nat -> Yk k mod M = (Cn P - G0) mod M.
Proof.
  intro Hk. destruct (gk_mod k) as (t & _ & E & _). pose proof (gk_le k n Hk) as Hle.
  unfold Yk. rewrite E. replace (Cn P - (G0 + t * M)) with (Cn P - G0 - t * M) by lia.
  apply sub_mod. lia.
Qed.
Lemma Yk_Z k : (k <= n)%nat ->
  (Z.of_N (Yk k) = psi (FO P tE) (s0N P) - Z.of_N (gk k) + (4 * Z.of_nat P + 9))%Z.
Proof.
  intro Hk. pose proof (gk_le k n Hk) as Hle. unfold Yk. rewrite N2Z.inj_sub by lia.
  unfold Cn. rewrite Z2N.id by exact HC. unfold Cz. rewrite psiO_cells. lia.
Qed.
Definition hk (k : nat) : nat := N.to_nat (hOf P (Yk k)).
Definition wk (k : nat) : list ps := lowW (Yk k) P.
Definition Wk (k : nat) : list ps := chW (hk k) (wk k).
Definition Bk (k : nat) : list ps := chB (hk k) (wk k).
Definition rk (k : nat) : nat := N.to_nat (valW (Bk k)).
Definition nk (k : nat) : nat := (3 + (3 * N.to_nat (s0N P - (valW (wk k) + offO P (hOf P (Yk k)))) + 2))%nat.
Theorem res_pass k : (k <= n)%nat ->
  PassOK P (N.to_nat (gk k)) (nk k) (Wk k) /\
  rnd (Wk k) = (blk (S P) (rk k), false, true) /\ (rk k < Lp (S P))%nat /\
  Tv (Bk k) + 2 * Yk k + 8 = 4 * p4 (S P) /\
  cE (S P) (N.of_nat (rk k)) = (Z.of_N (sD (Bk k)) + 4 * Z.of_nat P + 12)%Z /\
  (3 * Z.of_nat (rk k) = Z.of_N (Tv (Bk k)) + Z.of_N (sD (Bk k)))%Z.
Proof.
  intro Hk. pose proof (gk_le 0 k ltac:(clear;lia)) as Hge. cbn [gk] in Hge. pose proof (gk_le k n Hk) as Hle.
  assert (HY : Yk k < 2 * p4 (S P)) by (unfold Yk; lia).
  assert (HWk : passB P j (Yk k mod p4 (S j)) = true) by (fold M; rewrite (Yk_mod k Hk); exact Hwin).
  destruct (pass_win P j (gk k) (Yk k) HP ltac:(clear - HG0 HP Hdiv Hge M;lia) (Yk_Z k Hk) HY HWk) as (_ & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  fold (hk k) in H1, H2, H3, H4, H5, H6, H7. fold (wk k) in H1, H2, H3, H4, H5, H6, H7.
  fold (Wk k) in H1, H2. fold (Bk k) in H2, H3, H4, H5, H6, H7. fold (rk k) in H4, H5.
  split; [exact H1|]. split; [rewrite H2, H4 at 1; reflexivity|]. split; [exact H5|]. split; [exact H3|].
  unfold rk. rewrite N2Nat.id. split; [exact H6|]. rewrite N_nat_Z. exact H7.
Qed.
Theorem res_loop c l0 R :
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P c (map (fun k => N.to_nat (gk k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk k, Wk k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  intro Hd.
  pose proof (e16_loop P c HP Hd (map (fun k => (N.to_nat (gk k), (nk k, Wk k))) (rev (seq 0 (S n)))) l0 R) as X.
  rewrite !map_map in X. cbn [fst snd] in X. rewrite <- map_rev, rev_involutive in X. apply X.
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (k & <- & Hk). apply in_rev, in_seq in Hk.
  cbn [fst snd]. exact (proj1 (res_pass k ltac:(lia))).
Qed.
Definition Reg (k : nat) : Prop := (Z.of_N (sD (Bk k)) + 4 * Z.of_nat P + 12 = kc)%Z.
Definition kpZ : Z := (3 * kc - 12 * Z.of_nat (S P) - 28)%Z.
Definition V0 : Z := (4 * 4 ^ Z.of_nat (S P) - 8 - 2 * Cz P)%Z.
Definition c1Z : Z := ((2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12)) / 3)%Z.
Theorem res_chunk k : (k <= n)%nat -> Reg k -> lin3e16_turn.Chunk P kpZ kc (Wk k) (rk k) (nk k).
Proof.
  intros Hk HR. destruct (res_pass k Hk) as (H1 & H2 & H3 & _ & H5 & _).
  apply (PassOK_Chunk P _ _ _ _ kc H1 H2 H3). rewrite H5. exact HR.
Qed.
Lemma p4_Z a : Z.of_N (p4 a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem res_rho k : (k <= n)%nat -> Reg k ->
  (3 * Z.of_nat (rk k) = 2 * Z.of_N (gk k) + V0 + kc - 4 * Z.of_nat P - 12)%Z.
Proof.
  intros Hk HR. destruct (res_pass k Hk) as (_ & _ & _ & H4 & _ & H6).
  pose proof (gk_le k n Hk) as Hle.
  assert (EY : (Z.of_N (Yk k) = Cz P - Z.of_N (gk k))%Z).
  { unfold Yk. rewrite N2Z.inj_sub by lia. unfold Cn. rewrite Z2N.id by exact HC. reflexivity. }
  apply (f_equal Z.of_N) in H4. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_Z in H4.
  change (Z.of_N 2) with 2%Z in H4. change (Z.of_N 8) with 8%Z in H4. change (Z.of_N 4) with 4%Z in H4.
  unfold Reg in HR. unfold V0. clear - H4 H6 EY HR. lia.
Qed.
Theorem res_orbit k : (S k <= n)%nat -> Reg k -> Reg (S k) ->
  (Z.of_nat (rk (S k)) = 16 * Z.of_nat (rk k) + c1Z)%Z /\
  (3 * c1Z = 2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12))%Z.
Proof.
  intros Hk R1 R2. pose proof (res_rho k ltac:(lia) R1) as E1. pose proof (res_rho (S k) Hk R2) as E2.
  cbn [gk] in E2. rewrite N2Z.inj_add, N2Z.inj_mul in E2. change (Z.of_N 16) with 16%Z in E2.
  set (x := (Z.of_nat (rk (S k)) - 16 * Z.of_nat (rk k))%Z).
  assert (E : (2 * Z.of_N d - 15 * (V0 + kc - 4 * Z.of_nat P - 12) = x * 3)%Z) by (unfold x; clear - E1 E2; lia).
  assert (Ec : c1Z = x) by (unfold c1Z; rewrite E; apply Z.div_mul; lia).
  rewrite Ec. split; [unfold x; lia | clear - E; lia].
Qed.
Definition Qh (a : nat) : Z := (29 * Z.of_N (gk a) + 2 * Z.of_N d + Cz P - 2 * 4 ^ Z.of_nat (S P))%Z.
Theorem res_qY a : (S a <= n)%nat -> Reg a -> Reg (S a) -> lin3e19_cycle.qY P c1Z kpZ kc (rk a) = (2 * Qh a)%Z.
Proof.
  intros Ha R1 R2. destruct (res_orbit a Ha R1 R2) as [_ Ec]. pose proof (res_rho a ltac:(lia) R1) as E1.
  unfold lin3e19_cycle.qY, Qh, kpZ. unfold V0 in *. rewrite Nat2Z.inj_succ. clear - Ec E1. lia.
Qed.
Lemma Qh_mono a b : (a <= b)%nat -> (Qh a <= Qh b)%Z.
Proof. intro H. pose proof (gk_le a b H). unfold Qh. lia. Qed.
Lemma Qh_mod a : (0 <= Qh 0)%Z -> Z.to_N (Qh a) mod M = Z.to_N (Qh 0) mod M.
Proof.
  intro H0. destruct (gk_mod a) as (t & _ & E & _).
  assert (EQ : Z.to_N (Qh a) = Z.to_N (Qh 0) + (29 * t) * M).
  { apply N2Z.inj. rewrite N2Z.inj_add, N2Z.inj_mul, !Z2N.id; [| exact H0 | pose proof (Qh_mono 0 a ltac:(lia)); lia].
    unfold Qh. rewrite E. cbn [gk]. rewrite N2Z.inj_add, !N2Z.inj_mul. lia. }
  rewrite EQ. apply N.Div0.mod_add.
Qed.
Section Stack.
Variables (k0 m : nat).
Hypothesis Hm : (S m <= n)%nat.
Hypothesis HReg : forall k, (k <= S m)%nat -> Reg k.
Hypothesis Hq0 : (0 <= Qh 0)%Z.
Hypothesis Hq5 : (2 * Qh m <= 5 * 4 ^ Z.of_nat (S P))%Z.
Hypothesis HwinB : winB (S P) k0 j (Z.to_N (Qh 0) mod M) = true.
Theorem res_e19 a : (a <= m)%nat ->
  lin3e16_turn.Chunk P kpZ kc (Wk a) (rk a) (nk a) /\
  lin3e16_turn.Chunk P kpZ kc (Wk (S a)) (rk (S a)) (nk (S a)) /\
  (Z.of_nat (rk (S a)) = 16 * Z.of_nat (rk a) + c1Z)%Z /\
  (0 <= lin3e19_cycle.qY P c1Z kpZ kc (rk a))%Z /\
  (lin3e19_cycle.qY P c1Z kpZ kc (rk a) <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (lin3e19_cycle.qY P c1Z kpZ kc (rk a) / 2) mod 4 ^ N.of_nat (S j)) = true /\
  ((2 <= a)%nat -> Z.of_nat (rk a) = 256 * Z.of_nat (rk (a - 2)) + 17 * c1Z)%Z /\
  ((4 <= a)%nat -> Z.of_nat (rk (a - 2)) = 256 * Z.of_nat (rk (a - 4)) + 17 * c1Z)%Z.
Proof.
  intro Ha.
  assert (Hr : forall k, (k <= S m)%nat -> Reg k) by exact HReg.
  split; [apply res_chunk; [(clear - HG0 HP Ha Hdiv Hm M;lia) | apply Hr; (clear - Ha;lia)]|].
  split; [apply res_chunk; [(clear - HG0 HP Ha Hdiv Hm M;lia) | apply Hr; (clear - Ha;lia)]|].
  destruct (res_orbit a ltac:(lia) (Hr a ltac:(lia)) (Hr (S a) ltac:(lia))) as [Eo _].
  split; [exact Eo|].
  rewrite (res_qY a ltac:(clear - HG0 HP Ha Hdiv Hm M;lia) (Hr a ltac:(clear - Ha;lia)) (Hr (S a) ltac:(clear - Ha;lia))).
  pose proof (Qh_mono 0 a ltac:(lia)) as M1. pose proof (Qh_mono a m Ha) as M2.
  split; [lia|]. split; [lia|].
  split.
  { rewrite Z.mul_comm, Z.div_mul by lia. fold M. rewrite (Qh_mod a Hq0). exact HwinB. }
  assert (two : forall b, (2 <= b)%nat -> (b <= S m)%nat -> Z.of_nat (rk b) = (256 * Z.of_nat (rk (b - 2)) + 17 * c1Z)%Z).
  { intros b Hb Hbm.
    destruct (res_orbit (b - 2) ltac:(clear - HP Hb Hbm Hdiv Hm M;lia) (Hr (b - 2)%nat ltac:(clear - HP Hb Hbm M;lia)) (Hr (S (b - 2)) ltac:(clear - HP Hb Hbm Hdiv M;lia))) as [E1 _].
    destruct (res_orbit (b - 1) ltac:(clear - HG0 HP Hb Hbm Hdiv Hm M;lia) (Hr (b - 1)%nat ltac:(clear - HP Hb Hbm M;lia)) (Hr (S (b - 1)) ltac:(clear - HG0 HP Hb Hbm Hdiv M;lia))) as [E2 _].
    replace (S (b - 2)) with (b - 1)%nat in E1 by (clear - HP Hb Hdiv M;lia). replace (S (b - 1)) with b in E2 by lia. clear - E1 E2 HP Hdiv M;lia. }
  split.
  - intro H2. apply two; lia.
  - intro H4. replace (a - 4)%nat with (a - 2 - 2)%nat by (clear - H4 HP Hdiv M;lia). apply two; (clear - H4 HP Ha Hdiv M;lia).
Qed.
End Stack.
End Res.
Unset Default Proof Using.
End lin3e21_res.

Module lin3e21_chk.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3e16_res lin3s7_blk lin3e0_fastphi lin3e19_can lin3e19_cert
 lin3e21_pass lin3e21_res.
Local Open Scope N_scope.
Definition Vk (P : nat) (d G0 : N) (k : nat) : N := 4 * p4 (S P) - 8 - 2 * Yk P d G0 k.
Definition sdV (P : nat) (V : N) : N := lin3s11_train.sumLo (tl (digN V)) (S P) 0.
Fixpoint gkL (d g : N) (cnt : nat) : list N := match cnt with O => [] | S c => g :: gkL d (16 * g + d) c end.
Lemma gk_shift d g k : gk d (16 * g + d) k = 16 * gk d g k + d.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [gk]. rewrite IH. reflexivity. Qed.
Lemma gkL_nth d cnt : forall g k, (k < cnt)%nat -> nth k (gkL d g cnt) 0 = gk d g k.
Proof.
  induction cnt as [|c IH]; intros g k Hk; [lia|]. destruct k as [|k]; [reflexivity|].
  cbn [gkL nth]. rewrite IH by lia. apply gk_shift.
Qed.
Definition regG (P : nat) (C : N) (kc : Z) (g : N) : bool :=
  (Z.of_N (sdV P (4 * p4 (S P) - 8 - 2 * (C - g))) + 4 * Z.of_nat P + 12 =? kc)%Z.
Definition QhC (P : nat) (d : N) (cz : Z) (g : N) : Z := (29 * Z.of_N g + 2 * Z.of_N d + cz - 2 * 4 ^ Z.of_nat (S P))%Z.
Definition resB0 (P j k0 : nat) (d G0 : N) (n m : nat) : bool :=
  let cz := Cz P in let C := Z.to_N cz in let M := p4 (S j) in let Q0 := QhC P d cz G0 in
  Nat.leb 1 P && (0 <=? cz)%Z && (1 <=? G0) && ((15 * G0 + d) mod M =? 0) && (gk d G0 n <=? C)
  && (C - G0 <? 2 * p4 (S P)) && passB P j ((C - G0) mod M) && Nat.leb (S m) n
  && (0 <=? Q0)%Z && (2 * QhC P d cz (gk d G0 m) <=? 5 * 4 ^ Z.of_nat (S P))%Z
  && winB (S P) k0 j (Z.to_N Q0 mod M).
Definition regL (P : nat) (d G0 : N) (n : nat) (kc : Z) (cnt : nat) : bool :=
  let C := Cn P in let L := gkL d G0 cnt in forallb (fun k => regG P C kc (nth k L 0)) (seq 0 cnt).
Definition resB (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z) : bool :=
  resB0 P j k0 d G0 n m && regL P d G0 n kc (S (S m)).
Lemma resB0_parts P j k0 d G0 n m : resB0 P j k0 d G0 n m = true ->
  (1 <= P)%nat /\ (0 <= Cz P)%Z /\ 1 <= G0 /\ (15 * G0 + d) mod p4 (S j) = 0 /\ gk d G0 n <= Cn P /\
  Cn P - G0 < 2 * p4 (S P) /\ passB P j ((Cn P - G0) mod p4 (S j)) = true /\ (S m <= n)%nat /\
  (0 <= Qh P d G0 0)%Z /\ (2 * Qh P d G0 m <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (Qh P d G0 0) mod p4 (S j)) = true.
Proof.
  intro H. unfold resB0 in H. cbv zeta in H. fold (Cn P) in H.
  repeat (apply andb_prop in H as [H ?]).
  match goal with
  | H1 : winB _ _ _ _ = true, H2 : (2 * _ <=? _)%Z = true, H3 : (0 <=? QhC _ _ _ _)%Z = true,
    H5 : Nat.leb (S m) n = true, H6 : passB _ _ _ = true, H7 : (_ <? _) = true, H8 : (gk d G0 n <=? _) = true,
    H9 : (_ mod _ =? 0) = true, H10 : (1 <=? G0) = true, H11 : (0 <=? Cz P)%Z = true |- _ =>
      rename H1 into A1, H2 into A2, H3 into A3, H5 into A5, H6 into A6, H7 into A7, H8 into A8,
             H9 into A9, H10 into A10, H11 into A11
  end.
  apply Nat.leb_le in H, A5. apply Z.leb_le in A2, A3, A11. apply N.leb_le in A8, A10. apply N.ltb_lt in A7.
  apply N.eqb_eq in A9.
  repeat split; assumption.
Qed.
Lemma regL_nth P d G0 n kc cnt : regL P d G0 n kc cnt = true ->
  forall k, (k < cnt)%nat -> (k <= n)%nat -> regG P (Cn P) kc (gk d G0 k) = true.
Proof.
  intros H k Hk Hn. unfold regL in H. cbv zeta in H. rewrite forallb_forall in H.
  specialize (H k ltac:(apply in_seq; lia)). rewrite gkL_nth in H by lia. exact H.
Qed.
Lemma deb_dsweep P : debB P = true ->
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, debc P).
Proof.
  intro H. destruct (debB_spec P H) as (Yd & Ed & EY).
  apply rts_eqb_eq in EY. rewrite lin3m3_child.VplN_eq in Ed. rewrite Ed, EY.
  rewrite lin3c1_cfast2.phiONW2_phiON, lin3e0_fastphi.LpF_eq, <- lin3d31_orbit.phiO_N.
  replace (N.to_nat (2 * LpN P - 2)) with (2 * Lp P - 2)%nat by (rewrite LpN_eq; lia). reflexivity.
Qed.
Section Chk.
Variables (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z).
Hypothesis HB : resB P j k0 d G0 n m kc = true.
Lemma resB_parts :
  (1 <= P)%nat /\ (0 <= Cz P)%Z /\ 1 <= G0 /\ (15 * G0 + d) mod p4 (S j) = 0 /\ gk d G0 n <= Cn P /\
  Cn P - G0 < 2 * p4 (S P) /\ passB P j ((Cn P - G0) mod p4 (S j)) = true /\ (S m <= n)%nat /\
  (forall k, (k <= S m)%nat -> regG P (Cn P) kc (gk d G0 k) = true) /\
  (0 <= Qh P d G0 0)%Z /\ (2 * Qh P d G0 m <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (Qh P d G0 0) mod p4 (S j)) = true.
Proof.
  pose proof HB as H. unfold resB in H. apply andb_prop in H as [H0 HF].
  destruct (resB0_parts P j k0 d G0 n m H0) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  repeat (split; [assumption|]). split; [|repeat split; assumption].
  intros k Hk. exact (regL_nth P d G0 n kc (S (S m)) HF k ltac:(clear - Hk;lia) ltac:(clear - B1 B3 B4 B8 Hk;lia)).
Qed.
Lemma regB_Reg k : (k <= S m)%nat -> Reg P d G0 kc k.
Proof.
  intro Hk. destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & HF & _).
  specialize (HF k Hk). unfold regG in HF. apply Z.eqb_eq in HF. fold (Yk P d G0 k) in HF. fold (Vk P d G0 k) in HF.
  assert (Hkn : (k <= n)%nat) by (clear - HG0 HP Hdiv Hk Hm;lia).
  pose proof (Yk_mod P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k Hkn) as EM.
  assert (H4 : Yk P d G0 k mod 4 = 0) by (apply (passB_mod4 P j); rewrite EM; exact Hwin).
  pose proof (gk_le P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin 0 k ltac:(clear;lia)) as Hge. cbn [gk] in Hge.
  assert (HY : Yk P d G0 k < 2 * p4 (S P)) by (unfold Yk; clear - Hge Hlt; lia).
  assert (E : sD (Bk P d G0 k) = sdV P (Vk P d G0 k)).
  { unfold Bk, hk, wk. rewrite (chB_low P _ HP H4 HY). fold (Vk P d G0 k).
    unfold sdV. rewrite lin3s11_train.sumLo_eq, lin3s11_train.sD_lowW. apply N.add_0_l. }
  unfold Reg. rewrite E. exact HF.
Qed.
Theorem resB_loop c l0 R :
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P c (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P d G0 k, Wk P d G0 k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & _).
  exact (res_loop P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin c l0 R).
Qed.
Theorem resB_loop_deb l0 R : debB P = true ->
  cfgR l0 2 (enc (phiO P (2 * Lp P - 2))) (memR P (debc P) (map (fun k => N.to_nat (gk d G0 k)) (rev (seq 0 (S n)))) R) -[tm]->*
  cfgR (resN l0 (map (fun k => (nk P d G0 k, Wk P d G0 k)) (seq 0 (S n)))) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof. intro H. exact (resB_loop (debc P) l0 R (deb_dsweep P H)). Qed.
Theorem resB_e19 a : (a <= m)%nat ->
  lin3e16_turn.Chunk P (kpZ P kc) kc (Wk P d G0 a) (rk P d G0 a) (nk P d G0 a) /\
  lin3e16_turn.Chunk P (kpZ P kc) kc (Wk P d G0 (S a)) (rk P d G0 (S a)) (nk P d G0 (S a)) /\
  (Z.of_nat (rk P d G0 (S a)) = 16 * Z.of_nat (rk P d G0 a) + c1Z P d kc)%Z /\
  (0 <= lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a))%Z /\
  (lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a) <= 5 * 4 ^ Z.of_nat (S P))%Z /\
  winB (S P) k0 j (Z.to_N (lin3e19_cycle.qY P (c1Z P d kc) (kpZ P kc) kc (rk P d G0 a) / 2) mod 4 ^ N.of_nat (S j)) = true /\
  ((2 <= a)%nat -> Z.of_nat (rk P d G0 a) = 256 * Z.of_nat (rk P d G0 (a - 2)) + 17 * c1Z P d kc)%Z /\
  ((4 <= a)%nat -> Z.of_nat (rk P d G0 (a - 2)) = 256 * Z.of_nat (rk P d G0 (a - 4)) + 17 * c1Z P d kc)%Z.
Proof.
  destruct resB_parts as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & _ & Hq0 & Hq5 & HwB).
  exact (res_e19 P j d G0 n kc HP HC HG0 Hdiv Hmax Hlt Hwin k0 m Hm regB_Reg Hq0 Hq5 HwB a).
Qed.
End Chk.
End lin3e21_chk.
