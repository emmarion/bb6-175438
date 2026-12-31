(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e27_geo.
From L3 Require Import e38_to_e239_charge d0_to_e18_cycle e27_to_e38_up e37_to_e127_toti e108_to_xv8_fall e40_to_e273_merge e9_to_e16_pi landing
 r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e39_link.
Import lin3e27_geo lin3e38_k2.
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
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e34_tr lin3e38_sz lin3e104_cst lin3e40_cross lin3e108_end.
Local Open Scope Z_scope.
Definition LandOb (P h : nat) (c lo M : Z) : Prop :=
  forall r, r mod mZ h = c -> lo <= r <= M -> Lands P r.
(* A row of regular size P: its first price lo, its largest price M for a merge, and the landings of its residue c.
   Every other bound follows from the size. *)
Definition LvG (P h : nat) (c lam lo M : Z) : Prop :=
  SzOK P /\ 2 <= lam /\ 0 <= lo /\
  LandOb P h c lo M /\ 12 * Z.of_nat P + 16 + 4 * M <= 4 ^ Z.of_nat P.
Lemma wide_bounds P :
 RegSz P ->
 4^Z.of_nat P<=AP P /\
 AP P+1000<2*4^Z.of_nat (S P) /\
 32*Z.of_nat P+30<=KR P+4-3*AP P.
Proof.
 intro R. pose proof (proj1 R) as H. pose proof (L_A P R).
 pose proof (lin3e38_sz.A_big P R). pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 rewrite (KR_R P R),(AP_R P R),Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma six_long P : (2<=P)%nat -> (32*N.of_nat P+30<=6*lin3b1_jump.LpN P)%N.
Proof. intro H. pose proof (six_wide P H). lia. Qed.
Theorem LandOb_W P h c lo : RegSz P -> window P h c -> 6 <= lo -> LandOb P h c lo (AP P).
Proof.
  intros R W Lo r C B. replace r with (r - UKg P + UKg P) by ring. pose proof W as (_ & H & _). pose proof (proj1 R).
  apply (window_lands P P h c r W); [lia|lia|exact C|lia].
Qed.
Definition crossed (P : nat) (lo M r : Z) (rs : list Z) (Gx : N) : Prop :=
  let l := newL P r rs in
  CrossG P r (gapsOf P rs ++ [Gx]) /\ trR (KR P) r (map gz (gapsOf P rs)) = l /\
  rAt (KR P) r (map gz (gapsOf P rs)) = last l 0 /\ lo <= last l 0 <= M /\
  removelast (trR (KR P) r (map gz (gapsOf P rs ++ [Gx]))) = l /\
  rAt (KR P) r (map gz (gapsOf P rs ++ [Gx])) = gz Gx + 4 * last l 0 - KR P.
End lin3e40_lvg.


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
Lemma spread_split l : lamNext l-1=(l-1)*spread l. Proof. unfold lamNext,lin3e302_slope.spread,muL. ring. Qed.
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

Module lin3e522_pattern.
Import lin3e9_inv lin3e40_lvg.
Local Open Scope Z_scope.
Lemma class_tests {h c l lo M} P r :
 LvG P h c l lo M ->
 lo<=r<=M -> r mod mZ h=c ->
 Lands P r.
Proof.
 intros (_ & _ & _ & Land & _) X R. exact (Land _ R X).
Qed.
End lin3e522_pattern.

Module lin3e525_pass.
Import lin3e38_sz lin3e40_lvg lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e34_tr.
Local Open Scope Z_scope.
Definition tested P lo M r rs :=
 Forall (fun x=>lo<=x<=M) rs /\
 Forall (fun x=>lo<=x<=M /\ Lands P x) (newL P r rs).
Lemma tested_last {P lo M r rs} : tested P lo M r rs -> lo<=last (newL P r rs) 0<=M.
Proof. intros (_ & T). exact (proj1 (Forall_last_ne _ 0 _ T (trR_ne _ _ _))). Qed.
Lemma gap_data P rs :
 Forall (fun x=>32*Z.of_nat P+30<=KR P+4-3*x) rs ->
 map gz (gapsOf P rs)=map (gOut (KR P)) rs /\
 Forall (fun x=>(32*N.of_nat P+30<=x)%N) (gapsOf P rs).
Proof.
 intro F. unfold gapsOf. rewrite Forall_forall in F.
 rewrite map_map,Forall_map,Forall_forall.
 split;[apply map_ext_in|];intros x X;specialize (F x X);unfold gz,gOut.
 - rewrite Z2N.id by lia. lia.
 - lia.
Qed.
Lemma tested_cross P lo M r rs G :
 RegSz P -> M<=AP P ->
 tested P lo M r rs -> (32*N.of_nat P+30<=G)%N ->
 lin3e40_lvg.crossed P lo M r rs G.
Proof.
 intros Reg Top (B & T) H. pose proof (proj2 (proj2 (wide_bounds P Reg))) as F. unfold lin3e40_lvg.crossed. cbv zeta.
 assert (R:Forall (fun x=>32*Z.of_nat P+30<=KR P+4-3*x) rs) by (eapply Forall_impl;[|exact B];intros;cbv beta in *;lia).
 destruct (gap_data P rs R) as [E Big].
 assert (Y:rAt (KR P) r (map gz (gapsOf P rs))=last (newL P r rs) 0)
   by (rewrite E;unfold newL;symmetry;apply trR_last).
 assert (X:removelast (trR (KR P) r (map gz (gapsOf P rs++[G])))=newL P r rs)
   by (rewrite map_app;cbn [map];rewrite lin3e11_inv.trR_snoc,E;reflexivity).
 split.
 - split.
   + apply Forall_app. split;[exact Big|constructor;[exact H|constructor]].
   + rewrite X. eapply Forall_impl;[|exact T]. intros x [_ A]. exact A.
 - split;[rewrite E;reflexivity|]. split;[exact Y|]. split.
   + exact (tested_last (conj B T)).
   + split;[exact X|]. rewrite map_app. cbn [map]. rewrite lin3e32_lv2.rAt_snoc,Y. reflexivity.
Qed.
End lin3e525_pass.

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
