From BusyCoq Require TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e237_value lin3e257_div lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e27_law lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e276_enter lin3e525_tick lin3e257_gate lin3e277_balance lin3c9_glue lin3e103_asc lin3e223_place lin3e280_gap lin3e672_lean lin3e230_enter lin3v12_mid lin3x93_return.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition midRow23 d r rs G g gf := midScan d r rs /\
 readyGap d (rs,G,Some g,Some gf) /\
 lin3x93_return.route23 (dP d) (outR d r (length rs)) g /\ 0<=thirdGap (dP d) gf.
Theorem mid_child23 d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 midRow23 d r rs G g gf ->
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
Theorem mid_walk23 d r rs G g gf z R w T :
 let P:=dP d in let x:=lastPaid P r rs in
 midRow23 d r rs G g gf ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r (lvOf P (rs,G,Some g,Some gf)::z) R
 (lvOf P (afterCarry P r rs g)::w) T.
Proof.
 intros P x H Child X Y s n S0 E B l F.
 destruct (mid_child23 d r rs G g gf s n Y H S0 ltac:(fold P;lia))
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
