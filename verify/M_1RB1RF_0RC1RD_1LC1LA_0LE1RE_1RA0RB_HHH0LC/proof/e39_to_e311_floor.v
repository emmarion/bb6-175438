(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval e27_to_e38_up e28_to_e28_merge
 e37_to_e127_toti e40_to_e273_merge e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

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

Module lin3e40_lvg.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e27_merge lin3e28_merge lin3e34_tr lin3e15_ucls lin3e15_cross
 lin3e15_inst.
Local Open Scope Z_scope.
Definition ClsOb (cl : ucl) : Prop := uOK cl = true /\ URun cl /\ (ue cl <= 100)%N.
Definition LandOb (cl : ucl) (P h : nat) (c lo M : Z) : Prop :=
  forall r, r mod mZ h = c -> lo <= r <= M -> LandG cl P (Z.to_N r).
Definition LvG (cl : ucl) (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z) : Prop :=
  (2 <= P)%nat /\ 2 <= lam /\ ClsOb cl /\ 0 <= lo /\
  LandOb cl P h c lo M /\ (forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r) /\
  D0 = 2 * 4 ^ Z.of_nat (S P) - (KR P + Cw (S P) true) + Z.of_N (6 * LpN P - 6) /\
  mwin ent P k0 h (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true /\
  psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P))
    + 96 + 4 ^ Z.of_nat P - D0 < KR P /\
  0 <= D0 /\ D0 + 4 * M <= 4 ^ Z.of_nat P /\
  KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) + 4104 <= OGc (S P) (KR P) true /\
  0 <= KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) /\ 0 <= lin3d25_window.UoN P + lin3s6_kd.KdC P /\
  (4096 <= 6 * lin3e0_fastphi.LpF P)%N.
Lemma ClsOb_cfz : ClsOb ucfz.
Proof. split; [vm_compute; reflexivity|]. split; [exact ucfz_run|]. vm_compute. discriminate. Qed.
Theorem LandOb_W cl P h c lo M : WokG (AP P) cl P h c = true -> 0 <= lo -> (forall r, lo <= r <= M -> RangeZG cl P r) ->
  LandOb cl P h c lo M.
Proof.
  intros HW Hlo Hrng r Hr Hb. assert (H0 : 0 <= r) by (clear - Hlo Hb; lia).
  apply (WokG_land cl P h c); [exact HW|rewrite Z2N.id by exact H0; exact Hr|rewrite Z2N.id by exact H0; exact (Hrng r Hb)].
Qed.
Definition crossed (cl : ucl) (P : nat) (lo M r : Z) (rs : list Z) (Gx : N) : Prop :=
  let l := newL P r rs in
  CrossG cl P r (gapsOf P rs ++ [Gx]) /\ trR (KR P) r (map gz (gapsOf P rs)) = l /\
  rAt (KR P) r (map gz (gapsOf P rs)) = last l 0 /\ lo <= last l 0 <= M /\
  removelast (trR (KR P) r (map gz (gapsOf P rs ++ [Gx]))) = l /\
  rAt (KR P) r (map gz (gapsOf P rs ++ [Gx])) = gz Gx + 4 * last l 0 - KR P.
End lin3e40_lvg.

Module lin3e41_cyc.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e27_merge lin3e34_tr.
Local Open Scope Z_scope.
Section CycG.
Variable P : nat.
Local Notation A := (128 * 4 ^ Z.of_nat P).
Local Notation L6 := (6 * lin3e0_fastphi.LpF P)%N.
Local Notation K := (KR P).
Local Notation UKv := (lin3d25_window.UoN P + lin3s6_kd.KdC P).
Local Notation OG := (OGc (S P) (KR P) true).
Local Notation PEv := (PEc (S P) (KR P) true).
Local Notation psiE0 := (psi (FE (2 * S P + 2) tE) 0).
Local Notation cOvv := (Z.of_nat (cOv (2 * S P + 2))).
Definition plS (r : Z) (rs : list Z) (Gx : N) (ob : option N) : lst :=
  (newL P r rs, L6, Some (Z.to_N (gz Gx + 4 * last (newL P r rs) 0 - K - UKv)), ob).
Definition mgS (r : Z) (rs : list Z) (g : N) : lst :=
  (removelast (newL P r rs), Z.to_N ((A + 1) * last (newL P r rs) 0 + OG), None,
   Some (Z.to_N (Z.of_N g - 4 - (A * last (newL P r rs) 0 + PEv - psiE0) - cOvv))).
Definition ownS (rb0 : Z) (la : list Z) : N := Z.to_N ((A + 1) * last (newL P rb0 la) 0 + OG).
Definition gBS (rb0 : Z) (la : list Z) (g1 : N) : N := Z.to_N (Z.of_N g1 - 4 - (A * last (newL P rb0 la) 0 + PEv - psiE0) - cOvv).
End CycG.
End lin3e41_cyc.

Module lin3e39_ncfz.
Import lin3k_phi.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition ucb3 : lin3e15_ucls.ucl := lin3e15_ucls.mkU 3 [pB] [pB; pB] 9 8.
End lin3e39_ncfz.

Module lin3e40_clsx.
Import lin3r_rules lin3t_round lin3k_phi lin3r6_sym lin3r8_sym lin3r8_tab lin3r15_cont lin3r16_win.
Definition cxb : cls := mkC 3%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 67; PW8 68; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 2%N 10%N]) 292%N 0%nat.
Lemma cxb_ok : tabOK [cxb] = true. Proof. vm_compute. reflexivity. Qed.
Definition pxb : rpd :=
  RP [2%nat] [1; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 15 6
     [1; 1; 1; 1; 0]%nat t1 [] [Kv S0 1 2 10].
Lemma cxb_rp : rpOf cxb = Some pxb.
Proof. vm_compute. reflexivity. Qed.
Lemma cxb_bnd : cB cxb = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cxb_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 9)) (enc ([2%nat] ++ U ++ [1; 1; 1; 1; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 8)) *> rr).
Proof.
  intros Hc Hx HU. refine (class_run [cxb] cxb pxb 9 2 8 l c x U rr _ cxb_ok (or_introl eq_refl) cxb_rp cxb_bnd eq_refl eq_refl eq_refl Hc Hx HU _).
  cbn [pxb pRI semL8 fold_right semI8]. unfold xv. cbn [ex]. rewrite N.add_0_r, N.sub_0_r. reflexivity.
Qed.
Definition cxf : cls := mkC 6%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 94; PW8 68; PK8; PW8 23; PS8; PW8 31; PK8; PW8 23; PS8; PW8 74; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 2%N 10%N]) 349%N 0%nat.
Lemma cxf_ok : tabOK [cxf] = true. Proof. vm_compute. reflexivity. Qed.
Definition pxf : rpd :=
  RP [2%nat] [0; 0; 2; 1; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 15 6
     [1; 1; 0; 1; 1; 1; 1; 0]%nat t1 [] [Kv S0 1 2 10].
Lemma cxf_rp : rpOf cxf = Some pxf.
Proof. vm_compute. reflexivity. Qed.
Lemma cxf_bnd : cB cxf = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cxf_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 2; 1; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 9)) (enc ([2%nat] ++ U ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 8)) *> rr).
Proof.
  intros Hc Hx HU. refine (class_run [cxf] cxf pxf 9 2 8 l c x U rr _ cxf_ok (or_introl eq_refl) cxf_rp cxf_bnd eq_refl eq_refl eq_refl Hc Hx HU _).
  cbn [pxf pRI semL8 fold_right semI8]. unfold xv. cbn [ex]. rewrite N.add_0_r, N.sub_0_r. reflexivity.
Qed.
End lin3e40_clsx.

Module lin3e40_x.
Import lin3k_phi lin3e15_ucls lin3e15_cross lin3e15_inst lin3e39_ncfz lin3e40_lvg lin3e40_clsx.
Local Open Scope Z_scope.
Definition ucf3A : ucl := mkU 3 [lin3k_phi.pA; pDp; pB] [pB; lin3k_phi.pA; pB; pB] 9 8.
Definition ucf3C : ucl := mkU 3 [pC; pDp; pB] [pD; lin3k_phi.pA; pB; pB] 9 8.
Definition clsX : list ucl := [ucb3; ucf3A; ucf3C].
Lemma clsX_uOK : forallb (fun c => uOK c && (ue c <=? 100)%N && (0 <=? uD c) && (uD c <=? 1000))%bool clsX = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ucb3_run : URun ucb3.
Proof.
  intros l n x U rr Hn Hx HU. exact (cxb_run l n x U rr Hn Hx HU).
Qed.
Lemma ucf3A_run : URun ucf3A.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucf3A ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [1%nat])) by (apply Forall_snoc1; [exact HU|lia]).
  pose proof (cxf_run l n x (U ++ [1%nat]) rr Hn Hx HU') as R.
  replace ([2%nat] ++ U ++ dg [lin3k_phi.pA; pDp; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [1%nat]) ++ [0; 0; 2; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [pB; lin3k_phi.pA; pB; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [1%nat]) ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  exact R.
Qed.
Lemma ucf3C_run : URun ucf3C.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucf3C ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [0%nat])) by (apply Forall_snoc1; [exact HU|lia]).
  pose proof (cxf_run l n x (U ++ [0%nat]) rr Hn Hx HU') as R.
  replace ([2%nat] ++ U ++ dg [pC; pDp; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [0%nat]) ++ [0; 0; 2; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [pD; lin3k_phi.pA; pB; pB] ++ [0%nat]) with ([2%nat] ++ (U ++ [0%nat]) ++ [1; 1; 0; 1; 1; 1; 1; 0]%nat)
    by (cbn [dg app]; rewrite <- !app_assoc; reflexivity).
  exact R.
Qed.
Definition ClsD (cl : ucl) : Prop := ClsOb cl /\ 0 <= uD cl <= 1000.
Theorem clsX_D cl : In cl clsX -> ClsD cl.
Proof.
  intro Hin. pose proof clsX_uOK as HB. rewrite forallb_forall in HB. specialize (HB cl Hin).
  apply andb_prop in HB as [HB H4]. apply andb_prop in HB as [HB H3]. apply andb_prop in HB as [H1 H2].
  apply N.leb_le in H2. apply Z.leb_le in H3, H4.
  split; [|split; assumption]. split; [exact H1|]. split; [|exact H2].
  cbn [clsX In] in Hin. destruct Hin as [<-|[<-|[<-|[]]]]; [exact ucb3_run|exact ucf3A_run|exact ucf3C_run].
Qed.
End lin3e40_x.

Module lin3e302_slope.
Import lin3e27_geo lin3e39_link.
Local Open Scope Z_scope.
Definition slope l A F :=
 let m:=muL l in let L:=lamNext l in
 let c:=(A+1+4*l)*m^2 in let b:=l*m^3 in
 (L-1)*2*F*(A*b-c)+b+c+L*(4*m-A*m^2).
Lemma difference l k K U A O E Z0 C D F p J V B :
 let X:=EXG l k K U A O E D F p in let Y:=phiG l k K U A O E Z0 C D F J V B in
 X 1-X 0+lamNext l*(Y 1-Y 0)=15*slope l A F.
Proof.
 intros X Y. unfold X,Y,slope,EXG,phiG,gfG,EBG,Psi15G,g3G,rdG,rcG,rbG,scG,reG.
 ring.
Qed.
Definition spread l := (4*l+1)*(l*muL l+1).
Lemma shift_const l k x :
 (lamNext l-1)*x+tauG l k=spread l*vL l k x.
Proof. unfold spread,lamNext,vL,tauG,T4G,rcG,scG,reG,muL. ring. Qed.
Lemma cancel L t G r x e a b c k w :
 L*15*(G-4)=a*(x-t)+L*e ->
 15*r=15*G+(b+c*x) ->
 15*k=(1-L)*(60+e+b)+(a+c)*t ->
 a+L*c=15*w ->
 L*vL L k r=w*((L-1)*x+t).
Proof.
 intros S0 R K W. unfold vL.
 apply (Z.mul_reg_l _ _ 15);[lia|].
 replace (15*(L*((L-1)*r+k))) with (L*((L-1)*(15*r)+15*k)) by ring.
 rewrite R,K.
 replace (15*(w*((L-1)*x+t))) with (15*w*((L-1)*x+t)) by ring.
 rewrite <-W.
 replace (L*((L-1)*(15*G+(b+c*x))+((1-L)*(60+e+b)+(a+c)*t)))
   with ((L-1)*(L*15*(G-4))+L*((L-1)*(60+b+c*x)+((1-L)*(60+e+b)+(a+c)*t))) by ring.
 rewrite S0. ring.
Qed.
End lin3e302_slope.

Module lin3e503_direct.
(* A merge can use any certified residue window for the actual price.
   Keep the witness until the crossing supplies the concrete train. *)
Import lin3e9_inv lin3e28_merge.
Local Open Scope Z_scope.
Definition merge_test P D0 r :=
 exists k h, mwin false P k h
   (Z.to_N ((D0+4*(r mod mZ h)) mod 4^Z.of_nat (S (S h))))=true.
End lin3e503_direct.

Module lin3e522_pattern.
Import lin3e9_inv lin3e15_ucls lin3e40_lvg lin3e503_direct.
Local Open Scope Z_scope.
Lemma class_tests {cl h k0 c l k lo M D} P r :
 LvG cl P h c l k lo M false k0 D ->
 lo<=r<=M -> r mod mZ h=c ->
 LandG cl P (Z.to_N r) /\ merge_test P D r.
Proof.
 intros (_ & _ & _ & _ & Land & _ & _ & W & _) X R.
 split;[exact (Land _ R X)|]. exists k0,h. rewrite R. exact W.
Qed.
End lin3e522_pattern.

Module lin3e525_pass.
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e32_lv2 lin3e34_tr lin3e15_ucls.
Local Open Scope Z_scope.
Definition tested cl P lo M r rs :=
 Forall (fun x=>lo<=x<=M) rs /\
 Forall (fun x=>lo<=x<=M /\ LandG cl P (Z.to_N x)) (newL P r rs).
Lemma gap_data P rs :
 Forall (fun x=>4100<=KR P+4-3*x) rs ->
 map gz (gapsOf P rs)=map (gOut (KR P)) rs /\
 Forall (fun x=>(4096<=x)%N) (gapsOf P rs).
Proof.
 intro F. unfold gapsOf. rewrite Forall_forall in F.
 rewrite map_map,Forall_map,Forall_forall.
 split;[apply map_ext_in|];intros x X;specialize (F x X);unfold gz,gOut.
 - rewrite Z2N.id by lia. lia.
 - lia.
Qed.
Lemma tested_cross cl P lo M r rs G :
 (4<=P)%nat -> 0<=lo ->
 (forall x, lo<=x<=M -> 4100<=KR P+4-3*x) ->
 tested cl P lo M r rs -> (4096<=G)%N ->
 lin3e40_lvg.crossed cl P lo M r rs G.
Proof.
 intros _ L F (B & T) H. unfold lin3e40_lvg.crossed. cbv zeta.
 assert (R:Forall (fun x=>4100<=KR P+4-3*x) rs) by (eapply Forall_impl;[exact F|exact B]).
 destruct (gap_data P rs R) as [E Big].
 assert (Y:rAt (KR P) r (map gz (gapsOf P rs))=last (newL P r rs) 0)
   by (rewrite E;unfold newL;symmetry;apply trR_last).
 assert (X:removelast (trR (KR P) r (map gz (gapsOf P rs++[G])))=newL P r rs)
   by (rewrite map_app;cbn [map];rewrite lin3e11_inv.trR_snoc,E;reflexivity).
 split.
 - split.
   + apply Forall_app. split;[exact Big|constructor;[exact H|constructor]].
   + rewrite X. eapply Forall_impl;[|exact T]. intros x [D A]. split;[lia|exact A].
 - split;[rewrite E;reflexivity|]. split;[exact Y|]. split.
   + exact (proj1 (Forall_last_ne _ 0 _ T (trR_ne _ _ _))).
   + split;[exact X|]. rewrite map_app. cbn [map]. rewrite lin3e32_lv2.rAt_snoc,Y. reflexivity.
Qed.
End lin3e525_pass.

Module lin3e525_core.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_turn lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e503_direct
 lin3e15_cross lin3e15_ucls lin3e40_cross lin3e40_lvg.
Local Open Scope Z_scope.
Section Direct.
Variable cl : ucl.
Hypothesis C : ClsOb cl.
Variable P : nat.
Hypothesis HP : (4 <= P)%nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Lemma pattern_merge gs s n G : (s <= 2 * LpN (S P))%N ->
  CrossG cl P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> merge_test P D0 rl ->
  exists Bs s1 n1 rhoE nE, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - ue cl) /\
    mergeB (S P) s1 n1 (L6 - ue cl) (dtsN P) = Some (PE, rhoE, nE) /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * rl + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = A * rl + PEc q K true)%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))).
Proof.
  intros Hs HCZ r rl Hband (k & h & W).
  exact (mergeU_core cl (proj1 C) (proj1 (proj2 C)) (proj2 (proj2 C))
         P ltac:(lia) false k h (rl mod lin3e9_inv.mZ h) K D0 HK HD W Hhbc
         gs s n G Hs HCZ Hband eq_refl).
Qed.
End Direct.
End lin3e525_core.

Module lin3e525_raw.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e11_inv lin3e20_zone lin3e27_merge lin3e30_carry lin3e34_tr lin3e503_direct
 lin3e15_ucls lin3e40_cross lin3e40_lvg lin3e525_pass lin3e525_core.
Local Open Scope Z_scope.
Section BeforeAlignment.
Variable cl:ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let A := 128 * 4 ^ Z.of_nat P.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let UKv := lin3d25_window.UoN P + lin3s6_kd.KdC P.
Let OG := OGc q K true.
Let PEv := PEc q K true.
Let MR := MRof P M.
Let HP : (2 <= P)%nat. Proof. exact (proj1 HKc). Qed.
Let Hlo0 : 0 <= lo. Proof. exact (proj1 (proj2 (proj2 (proj2 HKc)))). Qed.
Let Hgap : forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))). Qed.
Let HD : D0 = 2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6).
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))). Qed.
Let Hhbc : psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))). Qed.
Let HD0 : 0 <= D0. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))). Qed.
Let HMb : D0 + 4 * M <= 4 ^ Z.of_nat P.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))). Qed.
Let HKU : 0 <= K + UKv.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))))). Qed.
Let HL6 : (4096 <= L6)%N.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))))). Qed.
Let Hcl : ClsOb cl. Proof. exact (proj1 (proj2 (proj2 HKc))). Qed.
Let HOG : K + UKv + 4104 <= OG.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))). Qed.
Let HUK : 0 <= UKv.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))))). Qed.
Let Hok : uOK cl = true. Proof. exact (proj1 Hcl). Qed.
Let Hrun : URun cl. Proof. exact (proj1 (proj2 Hcl)). Qed.
Let He : (ue cl <= 100)%N. Proof. exact (proj2 (proj2 Hcl)). Qed.
Let He4 : (ue cl <= 4096)%N. Proof. clear - He. lia. Qed.
Lemma A_nonnegG : 0 <= A.
Proof. unfold A. assert (0 <= 4 ^ Z.of_nat P) by (apply Z.pow_nonneg; lia). lia. Qed.
Lemma GI_big rs Gx ob : lin3e34_tr.GI P M (rs, Gx, None, ob) -> K + UKv + 4104 <= Z.of_N Gx.
Proof.
  cbn [lin3e34_tr.GI]. destruct ob; [exact (fun H => H)|]. unfold B0of. fold K UKv MR. generalize (MR + 4), K, UKv. clear. intros. lia.
Qed.
Hypothesis P4 : (4<=P)%nat.
Let B0 := B0of P M.
Lemma var_merged r rs : tested cl P lo M r rs -> merge_test P D0 (last (newL P r rs) 0) ->
  crossed cl P lo M r rs L6 /\ merged cl P K r (last (newL P r rs) 0) (gapsOf P rs).
Proof.
  intros HC HM. pose proof (tested_cross cl P lo M r rs L6 P4 Hlo0 Hgap HC HL6) as X. split; [exact X|].
  destruct X as (C1 & _ & C5 & C7 & _). fold K in C5. intros s n G Hs Er. subst r. rewrite <- C5 in HM |- *.
  apply (pattern_merge cl Hcl P P4 K D0 eq_refl HD Hhbc (gapsOf P rs) s n G Hs C1); [|exact HM].
  rewrite C5. clear - HD0 HMb C7 Hlo0. lia.
Qed.
Theorem var_place X r rs Gx ob z : GI P M (rs, Gx, None, ob) -> tested cl P lo M r rs ->
  let l := newL P r rs in
  let g' := Z.to_N (gz Gx + 4 * last l 0 - K - UKv) in
  AscV P X r (lvOf P (rs, Gx, None, ob) :: z) (Z.to_N X) (lvOf P (l, L6, Some g', ob) :: z) /\
  GI P M (l, L6, Some g', ob).
Proof.
  intros HG HC. pose proof (GI_big _ _ _ HG) as HGx.
  pose proof (tested_cross cl P lo M r rs Gx P4 Hlo0 Hgap HC
    ltac:(fold K UKv in HGx; clear - HGx HKU; lia)) as Pass.
  intros l g'. assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  pose proof Pass as (C1 & C4 & C5 & C7 & C8 & C9).
  fold l in C4, C5, C7, C8, C9. fold K in C4, C5, C8, C9.
  assert (Hl0 : 0 <= last l 0) by (clear - C7 Hlo0; lia).
  pose proof (ascV_placeG cl P X r (gapsOf P rs ++ [Gx]) ob z Hok Hrun He4 HP1 C1) as HA. cbv zeta in HA.
  fold K in HA. rewrite C8, C9 in HA. rewrite <- (KR_KU P HP1) in HA. fold K UKv in HA.
  assert (Hre : 0 <= gz Gx + 4 * last l 0 - K - UKv) by (unfold gz; clear - HGx Hl0; lia).
  split.
  - exact (HA ltac:(clear - Hre HUK; lia) Hre).
  - cbn [lin3e34_tr.GI]. unfold g'.
    destruct ob as [gf|]; (split; [reflexivity|]).
    + rewrite <- (Z2N.id _ Hre) in Hre. unfold gz in *. clear - HGx Hl0. lia.
    + cbn [lin3e34_tr.GI] in HG. unfold B0, B0of in HG. fold K UKv MR in HG. unfold gz. fold MR. revert HG. generalize (MR + 4). clear - Hl0. intros. lia.
Qed.
Theorem var_merge X r rs g z : GI P M (rs, L6, Some g, None) -> tested cl P lo M r rs ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let own := Z.to_N ((A + 1) * rl + OG) in
  let gB := Z.to_N (Z.of_N g - 4 - (A * rl + PEv - psi (FE PE tE) 0) - Z.of_nat (cOv PE)) in
  AscV P X r (lvOf P (rs, L6, Some g, None) :: z) (Z.to_N X) (lvOf P (removelast l, own, None, Some gB) :: z) /\
  GI P M (removelast l, own, None, Some gB).
Proof.
  intros HG HC l rl HM own gB.
  destruct (var_merged r rs HC HM) as [Pass C6].
  cbn [GI] in HG. destruct HG as (_ & Hg & Hroom).
  pose proof Pass as (_ & C4 & _ & C7 & _).
  fold l in C4,C7. fold K in C4. fold rl in C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  pose proof A_nonnegG as HA0.
  assert (HArl : A * rl <= A * M) by (apply Z.mul_le_mono_nonneg_l; [exact HA0|exact (proj2 C7)]).
  assert (HArl0 : 0 <= A * rl) by (apply Z.mul_nonneg_nonneg; assumption).
  assert (B2 : 0 <= (A + 1) * rl + OG) by (clear - HArl0 Hl0 HOG HKU; lia).
  assert (B3 : A * rl + PEv - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4).
  { fold MR in Hroom. revert Hroom HArl. unfold MR, MRof. fold A q K PE PEv. generalize (A * rl), (A * M), (psi (FE PE tE) 0), (cOv PE), PEv. clear. intros. lia. }
  split.
  - intros s n G S0 EX EG.
    destruct (C6 s n G S0 ltac:(clear - EG;lia)) as (Bs & a & b & rho & m & Path & Merge & O & V & Lbl).
    rewrite C4,EX in Lbl.
    replace (2*S P+2)%nat with (PEof P) in Merge by (unfold PEof;lia).
    exact (row_merge P K s n G X rl _ _ g z _ _ _ _ _ _ ltac:(clear - HP;lia)
      Path (raw_merge _ _ _ _ _ _ Merge) Hg B3 O V Lbl).
  - cbn [GI]. unfold own. rewrite (Z2N.id _ B2). clear - HArl0 Hl0 HOG. lia.
Qed.
End BeforeAlignment.
End lin3e525_raw.

Module lin3e523_paid.
Import lin3e27_geo lin3e39_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma scaled_mass l k r q :
 vL l k (Nat.iter q (scG l k) r)=l^Z.of_nat q*vL l k r.
Proof.
 induction q as [|q IH].
 - change (l^Z.of_nat 0) with 1. rewrite Z.mul_1_l. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   change (Nat.iter (S q) (scG l k) r) with (scG l k (Nat.iter q (scG l k) r)). rewrite vL_scG,IH. ring.
Qed.
End lin3e523_paid.

Module lin3e311_floor.
Import lin3e27_geo lin3e302_slope.
Local Open Scope Z_scope.
Lemma wide_difference l A :
 2<=l -> 128<=A ->
 let m:=muL l in
 A*lamNext l + A*m^2 <= A*(l*m^3)-(A+1+4*l)*m^2.
Proof.
 intros L U m. unfold lamNext. fold m.
 assert (M:2*l<=m) by (unfold m,muL;lia).
 assert (D:l^2+1<=l*m-1-l) by nia.
 assert (E:A*l^2+A<=A*(l*m)-(A+1+4*l)).
 { pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) D). nia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ (m^2) ltac:(nia) E). nia.
Qed.
Lemma slope_floor l A F : 2<=l -> 128<=A -> 1<=F ->
 F*A*lamNext l^2<=slope l A F.
Proof.
 intros L U V. pose proof (wide_difference _ _ L U) as H.
 pose proof (lamNext_ge l L) as T.
 unfold slope. cbv zeta in H |- *. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (Hb:0<b) by (unfold b;apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 assert (Hc:0<c) by (unfold c;apply Z.mul_pos_pos;nia).
 clearbody b c m N.
 assert (E:N*F<=(N-1)*2*F) by nia.
 assert (X:0<=A*m^2) by (apply Z.mul_nonneg_nonneg;nia).
 assert (B:N*F*(A*N+A*m^2)<=(N-1)*2*F*(A*b-c)).
 { apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact E|nia|exact H]. }
 assert (G:N*(A*m^2)<=N*F*(A*m^2)) by (apply Z.mul_le_mono_nonneg_r;[exact X|clear - T V;nia]).
 clear - B G Hb Hc M T U V X;nia.
Qed.
End lin3e311_floor.
