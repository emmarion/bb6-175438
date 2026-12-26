From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d25_comp lin3d27_death lin3m3_child lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3m2_ahalf lin3m1_ucert lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_dom lin3e11_inv lin3e13_turn lin3e13_cycle lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Section Cycle.
Variables (P h : nat) (c cr : Z).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Theorem e18_cycle13 Pb Wa rhoa na Wb rhob nb sf cE U inc lb K0 Ke W0 r0 G2 g (rz : list Z) X0 Xs :
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  rnd Wa = (blk Pb rhoa, false, true) -> rnd Wb = (blk Pb rhob, false, true) -> (rhoa < Lp Pb)%nat ->
  ChildCertU Pb rhob (3 * rhoa + na + 2) (S P) sf cE U inc ->
  (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
  (2 <= X0)%N -> N.to_nat (X0 - 2) = (4 + (usedF (FE Pb tE) rhoa rhoa + cOv Pb + (cE + G2)))%nat ->
  map (fun X => (X - 2)%N) Xs = gapsOf P rz ->
  (N.of_nat sf <= 2 * LpN (S P))%N ->
  let r' := (Z.of_nat g - Z.of_N (bOf (S P) (N.of_nat sf)))%Z in
  TrG P h c cr rz -> (r' mod mZ h = c)%Z ->
  match rz with [] => (0 <= vv cr r')%Z | r :: _ => r' = (256 * r + cr)%Z end ->
  (Z.of_N (RloN P) <= r')%Z ->
  (1021 ^ Z.of_nat (pred (length rz)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr))%Z ->
  let Gs := gapsOf P rz in
  let rz' := removelast (trR (KR P) r' (map gz Gs)) in
  let '(Bs, s', n', Ge) := crossSt P (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rz' /\ length rz' = length rz /\ Forall2 (fun a b => vv cr b = 256 * vv cr a)%Z rz rz' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] =
    Z.of_N (6 + 3 * N.of_nat sf + N.of_nat (inc + (3 + nb))) :: map (fun r => KR P + 6 - 3 * r)%Z rz' /\
  ((Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c)%Z /\
  match rev rz with [] => True | rl :: _ => (vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl)%Z end /\
  lin3w_wipe.CHr (resL (resL (ls lb K0) nb Wb) na Wa) (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 -[tm]->+
  cfgR (ls (ls lb K0) (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
       (tc t1 *> [S0]^^(N.to_nat Ge) *> [S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0).
Proof.
  intros HK HW0 Ha Hb Hr HC HU Hg HX0 EX0 EXs Hsf r' HI Hr' Haff Hlo Hcap Gs rz'.
  assert (HXs : Forall (fun X => (2 <= X)%N) Xs).
  { destruct HI as (_ & Hrng & _). exact (gaps_ge2 P rz Xs HP HL Hrng EXs). }
  pose proof (e18_c2c P h c cr HP HL HW rz (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) (ls lb K0)
                ([S1]^^6 *> rs (tl0 (lin3w_episodes.fw Ke W0)) r0) Hsf) as X.
  cbv zeta in X. rewrite nat_N_Z in X. specialize (X HI Hr' Haff Hlo Hcap).
  fold Gs in X. fold r' in X. fold rz' in X.
  destruct (crossSt P (N.of_nat sf) (N.of_nat (inc + (3 + nb))) (N.of_nat g) Gs) as [[[Bs s'] n'] Ge].
  destruct X as (Hs' & HI' & Hlen & HF & HB & Hres & Hfin & Run).
  split; [exact Hs'|]. split; [exact HI'|]. split; [exact Hlen|]. split; [exact HF|]. split; [exact HB|].
  split; [exact Hres|]. split; [exact Hfin|].
  rewrite !Nat2N.id in Run.
  eapply progress_evstep_trans; [|exact Run].
  apply (e13_turn Pb Wa rhoa na Wb rhob nb (S P) sf cE U inc lb K0 (Ke ++ btoks (rev (X0 :: Xs))) W0 r0 G2 g);
    try assumption.
  - apply Forall_app. split; [exact HK|]. apply btoks_ge2. apply Forall_rev. constructor; assumption.
  - rewrite e13_trail by (try assumption; constructor; assumption).
    rewrite EX0, EXs. reflexivity.
Qed.
End Cycle.
Definition hideP (A : Prop) : Prop := A.
Section Reservoir.
Variables (P0 h : nat) (c : Z).
Variables (c1 kp kc : Z).
Variable cEc : nat.
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Local Open Scope Z_scope.
Let F := FF P0.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : 30 * cr = 22185 * (30 * F - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc cEc 0.
Hypothesis Hres : (cr + 255 * c) mod mZ h = 0.
Hypothesis HU0 : 0 <= U16 P0.
Theorem e18_cycle Wa rhoa na Wb rhob nb ct sf inc lb K0 Ke W0 r0 (rz : list Z) X0 Xs xm x0 :
  Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = 16 * Z.of_nat rhoa + c1 ->
  Z.of_nat rhoa = 256 * x0 + 17 * c1 -> x0 = 256 * xm + 17 * c1 ->
  lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some (S P, sf, 4%nat, inc, cEc) ->
  (sf <= 2 * LpN (S P))%N ->
  (2 <= X0)%N -> map (fun X => (X - 2)%N) Xs = gapsOf P rz -> rz <> [] ->
  TrG P h c cr rz -> 30 * hd 0 rz = R30 P0 c1 kp kc cEc xm -> 30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0 ->
  Z.of_N (RloN P) <= cr + hd 0 rz ->
  let gz := Z.of_N X0 - 2 - 4 - Z.of_nat (usedF (FE Pb tE) rhoa rhoa) - Z.of_nat (cOv Pb) - Z.of_nat cEc - U16 P0 in
  let r' := gz - Z.of_N (bOf (S P) sf) in
  1021 ^ Z.of_nat (pred (length rz)) * (255 * (256 * hd 0 rz + cr) + cr)
    <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr) ->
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
  intros HK HW0 Ca Cb Hrb Hx0 Hxm HC Hsf HX0 EXs Hne HI Hr30 HX30 Hlo gz r' Hcap g n0 Gs rz'.
  apply (fun x : hideP _ => x) in Hcap.
  destruct (arrival30 P0 c1 kp kc cEc Wa rhoa na Wb rhob nb ct (S P) sf inc Ca Cb Hrb HC Hsf) as (_ & EO & EL).
  pose proof Ca as (Ha & Hra & Hna & Hca). pose proof Cb as (Hb & Hrb' & Hnb & Hcb).
  pose proof (r0_30 P0 c1 kp kc cEc x0 rhoa sf (Z.of_N X0) gz Hx0 Hra Hca HX30 EO Hsf eq_refl) as ER. fold r' in ER.
  assert (Er : r' = 256 * hd 0 rz + cr).
  { change (30 * r' = R30 P0 c1 kp kc cEc x0) in ER. rewrite (R30_aff P0 c1 kp kc cEc x0), Hxm in ER. rewrite (R30_aff P0 c1 kp kc cEc xm) in Hr30. fold F in ER, Hr30.
    clearbody r'. clear - ER Hr30 Hcr. revert ER Hr30 Hcr. generalize (R30 P0 c1 kp kc cEc 0) (hd 0 rz) F.
    intros R0 r0 f ER Hr30 Hcr. lia. }
  destruct rz as [|rh rz0] eqn:Erz; [congruence|]. cbn [hd] in *.
  pose proof HI as (Hres0 & Hrng0 & _ & _).
  assert (Hr0 : 0 <= rh) by (apply Forall_inv in Hrng0; destruct Hrng0 as [H1 _]; (clear - H1 Hres P; lia)).
  assert (HL1 : r' mod mZ h = c).
  { rewrite Er. apply aff_res; [apply mZ_pos| |exact Hres]. apply Forall_inv in Hres0. exact Hres0. }
  assert (Hr'lo : Z.of_N (RloN P) <= r') by (clear - Er F HL1 Hcr Hlo Hna Hnb Hr0 Hrb Hres Hx0 Hxm P gz r'; lia).
  assert (Hgz : 0 <= gz) by (unfold r' in Hr'lo; (clear - Er F HL1 Hcr Hlo Hna Hnb Hr'lo Hr0 Hrb Hres Hx0 Hxm P gz r'; lia)).
  split; [exact Er|]. split; [exact HL1|].
  assert (Hhd : hd 0 rz' = r').
  { unfold rz', Gs. cbn [gapsOf map trR].
    destruct (trR_hd (KR P) (map lin3e9_inv.gz (map (fun r1 => Z.to_N (KR P + 4 - 3 * r1)) rz0))
                (lin3e9_inv.gz (Z.to_N (KR P + 4 - 3 * rh)) + 4 * r' - KR P)) as [tl Etl].
    rewrite Etl. reflexivity. }
  split; [exact Hhd|]. split; [exact ER|].
  split.
  { unfold n0. rewrite <- EL. lia. }
  pose proof (lin3m3_child.childChk_cert _ _ _ _ _ _ _ _ _ HC) as Cert. rewrite !Nat2N.id in Cert.
  change (lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + Z.of_nat 4) with (U16 P0) in Cert.
  pose proof (e18_cycle13 P h c cr ltac:(unfold P; (clear - P Pb gz r'; lia)) HL HW Pb Wa rhoa na Wb rhob nb (N.to_nat sf) cEc (U16 P0)
                (N.to_nat inc) lb K0 Ke W0 r0 (Z.to_nat (gz + U16 P0)) g (rh :: rz0) X0 Xs HK HW0 Ha Hb Hra Cert
                ltac:((clear - Hr'lo P gz r'; lia)) ltac:(unfold g; (clear - HU0 Hr'lo P gz r'; lia)) HX0
                ltac:(unfold gz in *; (clear - HU0 Hr'lo P Pb gz r'; lia)) EXs ltac:(rewrite N2Nat.id; exact Hsf)) as X.
  cbv zeta in X. rewrite N2Nat.id in X.
  assert (Eg : Z.of_nat g = gz) by (unfold g; apply Z2Nat.id; exact Hgz). rewrite Eg in X.
  fold r' in X. unfold hideP in Hcap. rewrite <- Er in Hcap.
  specialize (X HI HL1 Er Hr'lo Hcap).
  fold n0 in X. fold Gs in X. fold rz' in X.
  destruct (crossSt P sf (N.of_nat n0) (N.of_nat g) Gs) as [[[Bs s'] n'] Ge].
  exact X.
Qed.
End Reservoir.
