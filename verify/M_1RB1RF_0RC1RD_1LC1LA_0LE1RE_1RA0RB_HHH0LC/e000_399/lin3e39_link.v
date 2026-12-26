From L3 Require Import lin3e27_geo lin3e38_k2.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section LinkG.
Variables lam kap : Z.
Variables K UKv Av OGt PEt psiE0 cOvv CDv FFc Pcz psiO0 uEcQ ccU Lf : Z.
Definition reG (r : Z) : Z := muL lam * r + 4 * kap.
Definition scG (r : Z) : Z := lam * r + kap.
Definition rbG (u : Z) : Z := reG (reG u).
Definition rcG (u : Z) : Z := reG (scG (reG u)).
Definition rdG (u : Z) : Z := reG (rcG u).
Definition T4G (u : Z) : Z := scG (rcG u).
Definition tauG : Z := T4G 0.
Definition g3G (u : Z) : Z := (Av + 1) * rbG u + OGt - 4 - K + 4 * rcG u - UKv.
Definition Psi15G (u : Z) : Z := CDv - 30 * FFc * (Av * rdG u + PEt - (g3G u - 4)).
Definition EXG (u : Z) : Z :=
  Psi15G u + 15 * ((Av + 1) * rdG u + OGt - 3 - (Av * rdG u + PEt) + (g3G u - 4)) + 5 * (2 * FFc + 12 * Pcz + 55).
Definition EBG (u : Z) : Z := Psi15G u - 15 * psiO0 + 15 * uEcQ.
Definition gfG (u : Z) : Z := - 4 - K + 4 * reG u - UKv - 4 - (Av * rbG u + PEt - psiE0) - cOvv.
Definition phiG (u : Z) : Z := 15 * (gfG u - ccU) - EBG u.
Lemma vL_reG r : vL lam kap (reG r) = muL lam * vL lam kap r.
Proof. unfold vL, reG, muL. ring. Qed.
Lemma vL_scG r : vL lam kap (scG r) = lam * vL lam kap r.
Proof. unfold vL, scG. ring. Qed.
Lemma T4G_lam u : T4G u = lamNext lam * u + tauG.
Proof. unfold tauG, T4G, rcG, scG, reG, lamNext, muL. ring. Qed.
Lemma vL_T4G u : vL lam kap (T4G u) = lamNext lam * vL lam kap u.
Proof. unfold T4G, rcG. rewrite vL_scG, vL_reG, vL_scG, vL_reG. unfold lamNext. ring. Qed.
Lemma EXG_aff u : EXG u = EXG 0 + (EXG 1 - EXG 0) * u.
Proof. unfold EXG, Psi15G, g3G, rdG, rcG, rbG, scG, reG. ring. Qed.
Lemma phiG_aff u : phiG u = phiG 0 + (phiG 1 - phiG 0) * u.
Proof. unfold phiG, gfG, EBG, Psi15G, g3G, rdG, rcG, rbG, scG, reG. ring. Qed.
Definition Sh0G (u Gx : Z) : Prop := lamNext lam * 15 * (Gx - 4) = (EXG 1 - EXG 0) * (u - tauG) + lamNext lam * EXG 0.
Definition sh0GB (u Gx : Z) : bool := lamNext lam * 15 * (Gx - 4) =? (EXG 1 - EXG 0) * (u - tauG) + lamNext lam * EXG 0.
Lemma sh0GB_ok u Gx : sh0GB u Gx = true -> Sh0G u Gx.
Proof. apply Z.eqb_eq. Qed.
Lemma sh0G_next u X2 : 15 * (X2 - 6) = EXG u -> Sh0G (T4G u) (X2 - 2).
Proof.
  intro H. unfold Sh0G. rewrite T4G_lam. rewrite (EXG_aff u) in H.
  replace (lamNext lam * 15 * (X2 - 2 - 4)) with (lamNext lam * (15 * (X2 - 6))) by ring. rewrite H. ring.
Qed.
Hypothesis EFf : FFc = 3 * Lf + 1.
Notation CONv := (CONa K UKv OGt PEt psiE0 cOvv Pcz psiO0 uEcQ ccU Lf).
Definition SFG (u : Z) : Z := 4 * reG u + rbG u + 4 * rcG u + rdG u + CONv.
Lemma EXphiG u : EXG u + phiG u = 15 * SFG u.
Proof. unfold EXG, phiG, EBG, gfG, g3G, Psi15G, SFG, CONa. rewrite EFf. ring. Qed.
Definition kapN : Z := (1 - lamNext lam) * (4 + SFG 0) + (SFG 1 - SFG 0) * tauG.
Lemma hkapG : 15 * kapN = (1 - lamNext lam) * (60 + EXG 0 + phiG 0) + (EXG 1 - EXG 0 + (phiG 1 - phiG 0)) * tauG.
Proof.
  pose proof (EXphiG 0) as E0. pose proof (EXphiG 1) as E1. unfold kapN.
  replace (EXG 1 - EXG 0 + (phiG 1 - phiG 0)) with (EXG 1 + phiG 1 - (EXG 0 + phiG 0)) by ring.
  replace (60 + EXG 0 + phiG 0) with (60 + (EXG 0 + phiG 0)) by ring. rewrite E0, E1. ring.
Qed.
Theorem link_eqG u Gx r2 X2 : Sh0G u Gx -> 15 * r2 = 15 * Gx + phiG u -> 15 * (X2 - 6) = EXG u ->
  15 * (lamNext lam * r2 + kapN) = 15 * (X2 - 2) + phiG (T4G u).
Proof.
  unfold Sh0G. intros H1 H2 H3. rewrite T4G_lam. rewrite (phiG_aff (lamNext lam * u + tauG)).
  rewrite (phiG_aff u) in H2. rewrite (EXG_aff u) in H3. pose proof hkapG as Hk.
  revert H1 H2 H3 Hk.
  generalize (EXG 0), (EXG 1 - EXG 0), (phiG 0), (phiG 1 - phiG 0), tauG, kapN, (lamNext lam). clear.
  intros e0 e1 p0 p1 t kn L H1 H2 H3 Hk.
  replace (15 * (L * r2 + kn)) with (L * (15 * r2) + 15 * kn) by ring. rewrite H2, Hk.
  replace (L * (15 * Gx + (p0 + p1 * u))) with (L * 15 * (Gx - 4) + 60 * L + L * p0 + L * p1 * u) by ring. rewrite H1.
  replace (15 * (X2 - 2)) with (15 * (X2 - 6) + 60) by ring. rewrite H3. ring.
Qed.
Theorem kap_formG c' : kapN + (lamNext lam - 1) * c' = (4 * lam + 1) * (lam * muL lam + 1) * ((lam - 1) * (c' - 4 - CONv) + 10 * kap).
Proof. unfold kapN, SFG, tauG, T4G, rdG, rcG, rbG, scG, reG, lamNext, muL. ring. Qed.
Theorem res_nextG m c : 0 < m -> (kap + (lam - 1) * c) mod m = 0 -> (kapN + (lamNext lam - 1) * (4 + CONv + 10 * c)) mod m = 0.
Proof.
  intros Hm H. rewrite kap_formG.
  replace ((lam - 1) * (4 + CONv + 10 * c - 4 - CONv) + 10 * kap) with (10 * (kap + (lam - 1) * c)) by ring.
  apply Z.mod_divide in H; [|lia]. destruct H as [t Ht]. rewrite Ht.
  apply Z.mod_divide; [lia|]. exists ((4 * lam + 1) * (lam * muL lam + 1) * (10 * t)). ring.
Qed.
End LinkG.
