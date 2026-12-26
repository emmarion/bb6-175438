From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m3_child lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e13_turn lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv lin3e18_cycle lin3e19_cert.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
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
