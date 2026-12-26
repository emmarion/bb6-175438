From BusyCoq Require TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e230_enter lin3e229_hit lin3e237_value lin3e257_div lin3e257_gate lin3e257_budget lin3e273_merge lin3e273_local lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3r13_psi lin3e9_unit lin3e9_inv lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_law lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition measured_child P x g u m :=
 (u<=2*LpN (S (Pnx P)))%N /\
 15*psi (FO (S (Pnx P)) tE) u=price3 P x g /\
 Z.of_N (6+3*u+m)=token P x g.
Local Opaque outR token bill KR thirdGap hitValue price3.
Theorem paid_child d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 LvD d -> InvLd d row -> Firstd d r rs -> payable d r (brief row) ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x D H F B S0 R.
 destruct (paid_room _ _ _ _ _ _ D H F B) as (C & E & (A & U & _) & _).
 assert (J:G=(6*lin3e0_fastphi.LpF P)%N).
 { exact (GI_L6a P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) rs G g (Some gf) H). }
 subst G. rewrite E in A. destruct A as (L & V & W).
 destruct (through_row d r rs g gf s n Y D H F C S0 R)
   as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 assert (Hg:(4100<=g)%N) by exact (proj2 (proj2 H)).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 destruct (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (gate_sound (pc3 P) _ rho (g-4)%N (hitValue P x (Z.of_N g))
    (dkc d) (djc d) (dkk d) J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(rewrite Q,N2Z.inj_sub by lia;reflexivity) L V W)
    as (ct & u & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T. rewrite J in M.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,u,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct u inc Hg O Q HC T)) _))).
 exact (enter_child P s n Y _ g gf Bs a b h rho m ct u inc
    ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.
