From BusyCoq Require Individual62.
From L3 Require lin3b1_jump lin3e0_fastphi lin3e11_inv lin3e15_ucls lin3e17_val lin3e17_valb lin3e20_asc lin3e20_zone lin3e257_gate lin3e276_trail lin3e27_merge lin3e30_carry lin3e30_lv2 lin3e32_lv2 lin3e34_tr lin3e38_sz lin3e40_cross lin3e41_tow lin3e525_pass lin3e525_tick lin3e767_cross lin3e772_bounds lin3e772_merge lin3e9_inv lin3e9_unit lin3m2_ahalf lin3r13_psi lin3r19_jump lin3s7_blk lin3t_round.
From L3 Require Import lin3e15_ucls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e276_trail.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_merge lin3e30_carry lin3e30_lv2 lin3e32_lv2 lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e257_gate lin3e525_pass lin3e40_cross lin3e772_bounds lin3e767_cross lin3e772_merge lin3e38_sz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition overScan d r rs :=
 let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 tested (dcl d) P (dlo d) (AP P) r rs /\
 x mod mZ (dh d)=dc d /\ mergeRange P (ue (dcl d)) x /\
 x=outR d r (length rs).
Lemma over_labels d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 overScan d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 mergeB (S P) a b h (dtsN P)=Some (E,rho,m) /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E (D & Reg & Gap & Paid & Res & Rng & _) S0 R.
 pose proof D as (HP & _ & Cl & LO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J).
 assert (K4:(4<=P)%nat) by (destruct Reg as [T _];unfold P;lia).
 fold P in Gap,Paid,Res,Rng,J.
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 fold P in Q,X,Z0,V. fold x in X,Z0.
 change (lastPaid P r rs) with x in Res,Rng.
 rewrite <-R in V.
 destruct Cl as (OK & Run & Bound).
 destruct (crossU_last (dcl d) P (gapsOf P rs) L s n G OK Run ltac:(lia) ltac:(lia) S0 V)
   as (Bs & a & b & HX & Hs1 & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite R in ERe,EU,EBl. rewrite Q in EBl. rewrite X in ERe,EU.
 assert (HL6:(126<=6*LpN P)%N) by (clear - K4;destruct P as [|[|p]];[lia|lia|];rewrite !LpN_S;pose proof (LpN_pos p);lia).
 assert (EL6:L=(6*LpN P)%N) by (unfold L;rewrite lin3e0_fastphi.LpF_eq;reflexivity).
 assert (CD:contactData P x (sixGap P-ue (dcl d)) a b).
 { change (sixGap P) with L. split;[exact Hs1|]. split;[rewrite EL6;clear - Bound HL6;lia|].
   split;[|exact EU]. unfold gz in ERe. revert ERe. rewrite EL6.
   generalize (bOf (S P) a). revert HL6 Bound. generalize (LpN P),(ue (dcl d)). clear. intros. lia. }
 destruct (merge_inside d x a b D Reg Res CD ltac:(clear - LO Z0;lia) Rng) as (rho & m & M & O & A).
 fold P in M,O,A. change (sixGap P) with L in M.
 assert (EP:PEof P=E) by (unfold PEof,E;lia). rewrite EP in M,A.
 exists Bs,a,b,(L-ue (dcl d))%N,rho,m.
 split;[exact HX|]. split;[exact M|]. split;[|exact (conj O A)].
 unfold left_labels. rewrite EBl,<-(KR_KU P ltac:(lia)). reflexivity.
Qed.
Theorem over_merge d r rs g z X :
 let P:=dP d in let x:=lastPaid P r rs in
 let A:=128*4^Z.of_nat P in let PE:=(2*S P+2)%nat in
 let OG:=OGc (S P) (KR P) true in let PEv:=PEc (S P) (KR P) true in
 overScan d r rs -> (4100<=g)%N -> 0<=(A+1)*x+OG ->
 A*x+PEv-psi (FE PE tE) 0+Z.of_nat (cOv PE)<=Z.of_N g-4 ->
 AscV P X r (lvOf P (rs,sixGap P,Some g,None)::z) (Z.to_N X)
  (lvOf P (removelast (newL P r rs),Z.to_N ((A+1)*x+OG),None,
     Some (Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))))::z).
Proof.
 intros P x A PE OG PEv Scan Hg Hown Hroom s n G Hs EX EG.
 assert (Er:Z.of_N G-Z.of_N (bOf (S P) s)=r) by (clear - EG;lia).
 destruct (over_labels d r rs s n G Scan Hs Er) as (Bs & s1 & n1 & h & rhoE & nE & HX & EM & EBl & OGe & PEe).
 fold P in HX,EM,EBl,OGe,PEe. fold PE in EM,PEe. change (last (newL P r rs) 0) with x in OGe,PEe.
 fold A OG in OGe. fold A PEv in PEe.
 destruct (mergeB_ok (S P) s1 n1 _ _ PE rhoE nE 4100 0inf 0inf EM ltac:(clear;lia)) as (_ & HrE & _).
 pose proof (used_psi (FE PE tE) rhoE rhoE (or_introl eq_refl)
               ltac:(change (maxSN (FE PE tE)) with (LpN PE-1)%N;clear - HrE;lia) ltac:(clear;lia)) as EU.
 rewrite N.sub_diag in EU.
 assert (Hroom':(usedFN (FE PE tE) rhoE rhoE+N.of_nat (cOv PE)<=g-4)%N).
 { revert Hroom EU PEe Hg. generalize (psi (FE PE tE) rhoE),(psi (FE PE tE) 0),(A*x),PEv,
     (usedFN (FE PE tE) rhoE rhoE),(cOv PE). clear. intros. lia. }
 pose proof (ascR_merge P s n G (gapsOf P rs++[sixGap P]) g z Bs s1 n1 h PE rhoE nE HX EM Hg Hroom') as HA.
 unfold left_labels in EBl.
 assert (EBl':map Z.of_N (rev Bs)++[Z.of_N (5+3*rhoE+nE)]=
    X::(map (fun v=>KR P+6-3*v) (removelast (newL P r rs))++[Z.of_N (5+3*rhoE+nE)])).
 { rewrite EBl,EX. reflexivity. }
 destruct (newGs_vals Bs (5+3*rhoE+nE)%N _ _ EBl') as [F1 F2].
 rewrite F2,map_app,map_map in HA. cbn [map] in HA.
 assert (EF:fst (newGs Bs (5+3*rhoE+nE)%N)=Z.to_N X) by (rewrite <-F1,N2Z.id;reflexivity).
 rewrite EF in HA.
 assert (EMp:map (fun v:Z=>Z.to_N (KR P+6-3*v-2)) (removelast (newL P r rs))=
    gapsOf P (removelast (newL P r rs))).
 { unfold gapsOf. apply map_ext. intro v. f_equal. lia. }
 rewrite EMp in HA.
 assert (E1:Z.to_N (Z.of_N (5+3*rhoE+nE)-2)=Z.to_N ((A+1)*x+OG)).
 { f_equal. revert OGe. generalize ((A+1)*x),OG. clear. intros. lia. }
 assert (E2:(g-4-usedFN (FE PE tE) rhoE rhoE-N.of_nat (cOv PE))%N=
    Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))).
 { revert EU PEe Hroom'. generalize (psi (FE PE tE) rhoE),(psi (FE PE tE) 0),(A*x),PEv,
     (usedFN (FE PE tE) rhoE rhoE),(cOv PE). clear. intros. lia. }
 rewrite E1,E2 in HA. exact HA.
Qed.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap further lin3e223_place.bigToken.
Local Open Scope nat_scope.
