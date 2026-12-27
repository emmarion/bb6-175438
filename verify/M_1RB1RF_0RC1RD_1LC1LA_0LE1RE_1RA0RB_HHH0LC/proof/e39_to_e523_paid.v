(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d31_to_e16_pi e16_to_e16_chk e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall
 e30_to_e40_chk m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e39_link.
Import lin3e27_geo lin3e38_k2 Znumtheory.
Local Open Scope Z_scope.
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
End lin3e39_link.

Module lin3e39_cyc.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge
 lin3e27_law lin3e27_inv lin3e34_tr lin3e39_link.
Lemma last_map_ne {A B} (f : A -> B) (d : A) (d' : B) : forall l, l <> [] -> last (map f l) d' = f (last l d).
Proof.
  induction l as [|x l IH]; intro H; [congruence|]. destruct l as [|y l]; [reflexivity|].
  change (last (map f (x :: y :: l)) d') with (last (map f (y :: l)) d'). change (last (x :: y :: l) d) with (last (y :: l) d).
  apply IH. discriminate.
Qed.
Lemma trR_geo lam kap K : 2 <= lam -> forall rs r, rs <> [] -> GeoL lam kap rs -> r = lam * hd 0 rs + kap ->
  trR K r (map (gOut K) rs) = map (scG lam kap) rs ++ [reG lam kap (last rs 0)].
Proof.
  intro Hl. induction rs as [|x rs IH]; intros r Hne HG Hr; [congruence|]. destruct rs as [|y tl].
  - cbn [map trR app last hd] in *. unfold scG, reG, gOut, muL. subst r. f_equal. f_equal. ring.
  - cbn [hd] in Hr. destruct HG as [H1 HG].
    change (trR K r (map (gOut K) (x :: y :: tl))) with (r :: trR K (gOut K x + 4 * r - K) (map (gOut K) (y :: tl))).
    change (last (x :: y :: tl) 0) with (last (y :: tl) 0).
    rewrite (IH (gOut K x + 4 * r - K) ltac:(discriminate) HG).
    + cbn [map app]. unfold scG at 1. rewrite Hr. reflexivity.
    + cbn [hd]. assert (E : (lam - 1) * (gOut K x + 4 * r - K) = (lam - 1) * (lam * y + kap)).
      { subst r. unfold gOut. unfold vL, muL in H1. clear - H1.
        replace ((lam - 1) * (K - 3 * x + 4 * (lam * x + kap) - K)) with ((4 * lam - 3) * ((lam - 1) * x + kap) - kap) by ring.
        rewrite <- H1. ring. }
      apply Z.mul_reg_l in E; [exact E|clear - Hl; lia].
Qed.
Lemma trR_geo_last lam kap K rs r : 2 <= lam -> rs <> [] -> GeoL lam kap rs -> r = lam * hd 0 rs + kap ->
  last (trR K r (map (gOut K) rs)) 0 = reG lam kap (last rs 0) /\
  last (removelast (trR K r (map (gOut K) rs))) 0 = scG lam kap (last rs 0).
Proof.
  intros Hl Hne HG Hr. rewrite (trR_geo lam kap K Hl rs r Hne HG Hr). split.
  - apply last_last.
  - rewrite removelast_last. apply last_map_ne. exact Hne.
Qed.
Section CycL.
Variables (P h:nat) (c lam kap lo:Z).
Local Notation A := (128 * 4 ^ Z.of_nat P).
Local Notation K := (KR P).
Local Notation UKv := (lin3d25_window.UoN P + lin3s6_kd.KdC P).
Local Notation OG := (OGc (S P) (KR P) true).
Local Notation PEv := (PEc (S P) (KR P) true).
Local Notation psiE0 := (psi (FE (2 * S P + 2) tE) 0).
Local Notation cOvv := (Z.of_nat (cOv (2 * S P + 2))).
Local Notation psiO0 := (psi (FO (2 * (2 * P + 3) + 3) tE) 0).
Local Notation uEcQ := (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3))).
Local Notation ccU := (Z.of_nat (debc (2 * P + 3)) + U16' P).
Local Notation Lf := (Z.of_N (LpN (2 * P + 4))).
Local Notation phiL := (phiG lam kap K UKv A OG PEv psiE0 cOvv (CD P) (FF (2 * P + 3)) psiO0 uEcQ ccU).
Local Notation Sh0L := (Sh0G lam kap K UKv A OG PEv (CD P) (FF (2 * P + 3)) (Z.of_nat (2 * P + 3))).
Local Notation kapL := (kapN lam kap K UKv OG PEv psiE0 cOvv (Z.of_nat (2 * P + 3)) psiO0 uEcQ ccU Lf).
Lemma first_hd r rs : rs <> [] -> First h c lam kap lo r rs -> r = lam * hd 0 rs + kap.
Proof. intros Hne (_ & _ & H). destruct rs as [|r0 tl]; [congruence|exact H]. Qed.
Variables (h' : nat) (c' lo' : Z).
Definition LinkI (rs : list Z) (Gx : N) (r2 : Z) : Prop :=
  Sh0L (last rs 0) (Z.of_N Gx) /\ 15 * r2 = 15 * Z.of_N Gx + phiL (last rs 0) /\ r2 mod mZ h' = c' /\ lo' <= r2 /\
  0 <= vL (lamNext lam) kapL r2.
Theorem link_first rs Gx r2 rs' : LinkI rs Gx r2 -> match rs' with [] => True | x :: _ => r2 = lamNext lam * x + kapL end ->
  First h' c' (lamNext lam) kapL lo' r2 rs'.
Proof.
  intros (_ & _ & Hc & Hlo & Hv) Hh. split; [exact Hc|]. split; [exact Hlo|]. destruct rs' as [|x tl]; [exact Hv|exact Hh].
Qed.
End CycL.
End lin3e39_cyc.

Module lin3e523_paid.
Import lin3e27_geo lin3e39_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Lemma scaled_mass l k r q :
 vL l k (Nat.iter q (scG l k) r)=l^Z.of_nat q*vL l k r.
Proof.
 induction q as [|q IH].
 - change (l^Z.of_nat 0) with 1. rewrite Z.mul_1_l. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   change (Nat.iter (S q) (scG l k) r) with (scG l k (Nat.iter q (scG l k) r)). rewrite vL_scG,IH. ring.
Qed.
End lin3e523_paid.
