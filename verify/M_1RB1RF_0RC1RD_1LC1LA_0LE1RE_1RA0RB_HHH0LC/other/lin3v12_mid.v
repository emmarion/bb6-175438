From BusyCoq Require TM.
From L3 Require lin3d40_bridge lin3e0_fastphi.
From L3 Require Import lin3e15_ucls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e237_value lin3e257_div lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3m3_child lin3r13_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e9_ret lin3e11_inv lin3e17_valb lin3e17_ret lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e276_enter lin3e525_tick lin3e257_gate lin3e582_route lin3e277_balance lin3e525_pass lin3e40_cross lin3e772_bounds lin3e767_cross lin3e767_merge lin3e772_merge lin3e38_sz lin3c9_glue lin3e103_asc lin3e223_place lin3e280_gap lin3e672_lean lin3v12_ends lin3e774_merge lin3e774_inside lin3e774_residue lin3e774_land lin3e230_enter.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mergesAt d x :=
 let P:=dP d in let G:=(sixGap P-ue (dcl d))%N in
 forall a b, contactData P x G a b -> exists i m,merges P a b G i m /\ costData P x i m.
Lemma middle_at d x :
 LvD d -> RegSz (dP d) -> middle (dP d) x -> good (dP d) (dh d) (startT (dP d) x) -> mergesAt d x.
Proof. intros D R M Gd a b C. exact (middle_merge d x a b D R M Gd C). Qed.
Lemma inside_at d x :
 LvD d -> RegSz (dP d) -> x mod mZ (dh d)=dc d -> 0<=x -> mergeRange (dP d) (ue (dcl d)) x -> mergesAt d x.
Proof.
 intros D R Res Pos Rng a b C.
 destruct (lin3e772_merge.merge_inside d x a b D R Res C Pos Rng) as (rho & m & M & Cost).
 exists rho,m. split;[|exact Cost]. split.
 - exact (proj1 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ 4100%N 0inf 0inf M ltac:(clear;lia)))).
 - intros g l rr Hg. exact (proj2 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ g l rr M Hg))).
Qed.
Definition midScan d r rs :=
 let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 tested (dcl d) P (dlo d) (AP P) r rs /\
 0<=x /\ mergesAt d x /\
 x=outR d r (length rs).
Theorem enter_merges P s n G Gs g gf Bs s1 n1 Ge rhoE nE ct s2 inc :
 (1<=P)%nat -> Crosses P s n G Gs Bs s1 n1 Ge ->
 merges P s1 n1 Ge rhoE nE -> (4100<=g)%N ->
 childChk (2*P+3) rhoE (g-4) ct=Some (S (Pnx P),s2,4%nat,inc,debc (2*P+3)) ->
 (0<=thirdGap P gf)%Z -> (0<=U16' P)%Z ->
 forall l Rt, upAt P l s n G (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+nE)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros H (_ & _ & R) EM Hg HC Hy HU l Rt.
 assert (J:(Z.of_nat (debc (2*P+3))+U16' P<=Z.of_N gf)%Z) by (unfold thirdGap in Hy;lia).
 pose proof (carry_merges P s1 n1 Ge rhoE nE (2*P+3) ct
   (S (Pnx P)) s2 4 inc (debc (2*P+3)) g (N.to_nat gf-debc (2*P+3)) (N.to_nat (Z.to_N (thirdGap P gf)))
   (ls l (btoks Bs)) (den Rt 0inf) EM Hg ltac:(unfold PEof;lia) HC
   ltac:(change (Z.of_nat 4) with 4%Z;unfold U16' in HU,J;clear - HU J;lia)
   ltac:(change (Z.of_nat 4) with 4%Z;pose proof (Z2N.id _ Hy) as E;unfold thirdGap,U16' in *;clear - HU J E;lia)) as W.
 unfold upAt,denZ. cbn [runsZ]. rewrite trailRuns_den,denA_some by exact H.
 unfold runsB. rewrite sRuns_den,lin3d40_bridge.den_cons1.
 replace (debc (2*P+3)+(N.to_nat gf-debc (2*P+3)))%nat with (N.to_nat gf) in W by (clear - HU J;lia).
 eapply evstep_progress_trans;[apply R|exact W].
Qed.
Lemma mid_labels d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 midScan d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 merges P a b h rho m /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E (D & Reg & Gap & Paid & _ & HM & _) S0 R.
 pose proof D as (HP & _ & Cl & LO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J).
 assert (K4:(4<=P)%nat) by (destruct Reg as [T _];unfold P;lia).
 fold P in Gap,Paid,HM,J.
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 fold P in Q,X,Z0,V. fold x in X,Z0.
 change (lastPaid P r rs) with x in HM.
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
 destruct (HM a b CD) as (rho & m & M & O & A).
 fold P in M,O,A. change (sixGap P) with L in M.
 assert (EP:PEof P=E) by (unfold PEof,E;lia). rewrite EP in A.
 exists Bs,a,b,(L-ue (dcl d))%N,rho,m.
 split;[exact HX|]. split;[exact M|]. split;[|exact (conj O A)].
 unfold left_labels. rewrite EBl,<-(KR_KU P ltac:(lia)). reflexivity.
Qed.
Definition midRow d r rs G g gf := midScan d r rs /\
 readyGap d (rs,G,Some g,Some gf) /\
 route (dP d) (outR d r (length rs)) g /\ 0<=thirdGap (dP d) gf.
Theorem mid_child d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 midRow d r rs G g gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x (Scan & (HG & Hg) & (L & V & W) & U) S0 R.
 pose proof Scan as (D & _ & _ & _ & _ & _ & E).
 change (G=(6*lin3e0_fastphi.LpF P)%N) in HG. subst G.
 destruct (mid_labels d r rs s n Y Scan S0 R)
   as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 pose proof (proj1 M) as I. replace (PEof P) with (2*S P+2)%nat in I by (unfold PEof;lia).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (W (pc3 P) rho (g-4)%N J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(fold P;rewrite Q,N2Z.inj_sub by lia;reflexivity))
    as (ct & u & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,u,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct u inc Hg O Q HC T)) _))).
 exact (enter_merges P s n Y _ g gf Bs a b h rho m ct u inc
    ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.
Local Opaque token thirdGap further bigToken.
Local Open Scope nat_scope.
Theorem mid_walk d r rs G g gf z R w T :
 let P:=dP d in let x:=lastPaid P r rs in
 midRow d r rs G g gf ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r (lvOf P (rs,G,Some g,Some gf)::z) R
 (lvOf P (afterCarry P r rs g)::w) T.
Proof.
 intros P x H Child X Y s n S0 E B l F.
 destruct (mid_child d r rs G g gf s n Y H S0 ltac:(fold P;lia))
   as (Bs & u & m & Labels & Ge & M & Path).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 H))) M) as [J A].
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 H))))))) as L.
 change (x=outR d r (length rs)) in L.
 change (Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf (S (Pnx P)) u)=
   further P (outR d r (length rs)) g gf)%Z in A.
 rewrite <-L in A.
 specialize (Child (Z.of_N (bigToken u m)) (Z.to_N (thirdGap P gf)) u m J eq_refl ltac:(lia)).
 rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs)) (FinS_ls l _ F)) as (Us & b & R0 & Run & Ge2 & V & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l (runsZ (Pnx P) z R)) _).
   unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact V|].
   rewrite gapsR_app,Gap,<-E,N2Z.id.
   pose proof (proj2 (proj2 M)) as Pay. rewrite <-L in Pay.
   change (Z.of_N (bigToken u m)=token P x g) in Pay.
   unfold afterCarry. fold x. rewrite <-Pay,N2Z.id.
   exact (restore_row _ _ _ _ _ _ (bigToken u m) (runsZ (Pnx P) w T) Labels).
Qed.
