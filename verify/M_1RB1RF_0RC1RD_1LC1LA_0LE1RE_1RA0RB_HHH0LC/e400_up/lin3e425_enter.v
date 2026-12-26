From BusyCoq Require Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3e0_fastphi lin3e17_valb lin3e19_cert lin3e20_asc lin3e20_zone lin3e229_hit lin3e230_cost lin3e230_enter lin3e237_value lin3e257_budget lin3e257_exit lin3e257_gate lin3e276_enter lin3e276_trail lin3e276_value lin3e27_law lin3e30_e2c lin3e34_tr lin3e35_cst lin3e36_deb lin3e41_tow lin3e424_gate lin3e93_sweep lin3e9_inv lin3e9_unit lin3m3_child lin3r13_psi lin3r_round lin3r_rules lin3t_round.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e36_deb lin3e41_tow lin3e230_enter lin3e229_hit lin3e237_value lin3e257_gate lin3e257_budget lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3m3_child lin3r13_psi lin3e9_unit lin3e9_inv lin3e17_valb lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_law lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_exit lin3e276_enter lin3e424_gate lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma ad_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 adGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros -> L R G E B T W.
 destruct (debB_spec P (debB_all P ltac:(lia))) as (y & D & A).
 assert (U:(2*Z.to_N Y<=5*4^N.of_nat (S P))%N).
 { apply N2Z.inj_le. rewrite !N2Z.inj_mul,Z2N.id by exact B.
   rewrite N2Z.inj_pow,nat_N_Z. exact T. }
 assert (V:Z.of_N (Z.to_N Y)=(psi (FE (S P) tE) rho-Z.of_N g+(4*Z.of_nat (S P)+8))%Z).
 { rewrite Z2N.id by exact B. symmetry. exact E. }
 exact (ad_child P rho g _ y (Z.to_N Y) a j k L ltac:(lia) G D A V U W).
Qed.
Definition allowed d r (v:fields) :=
 let '(j,_,a,b):=v in let P:=dP d in let x:=outR d r j in
 match a,b with
 | Some g,Some f =>
   let Y:=hitValue P x (Z.of_N g) in
   x<=dM d /\ 0<=Y /\ 0<=thirdGap P f /\
   adGate (2*S P+2) (dkc d) (djc d) 0 (Z.to_N Y mod 4^N.of_nat (S (djc d)))=true
 | _,_=>False
 end.
Local Opaque outR lin3e257_div.token lin3e257_div.bill KR thirdGap hitValue price3.
Theorem ad_enter d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 LvD d -> InvLd d row -> Firstd d r rs -> allowed d r (brief row) -> 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x D H F B Bound S0 R.
 pose proof (proj2 (scalar_room d row r D H F) (proj1 B)) as C.
 pose proof (scalar_exit d row r D H F) as E.
 destruct (proj2 B) as (L & U & W).
 assert (V:2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2)).
 { rewrite p4_eq in Bound. change (0<=hitValue P x (Z.of_N g)) in L. lia. }
 assert (J:G=(6*lin3e0_fastphi.LpF P)%N).
 { exact (GI_L6a P (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) rs G g (Some gf) H). }
 subst G.
 destruct (through_row d r rs g gf s n Y D H F C S0 R)
   as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 assert (Hg:(4100<=g)%N) by exact (proj2 (proj2 H)).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 destruct (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (ad_sound (pc3 P) _ rho (g-4)%N (hitValue P x (Z.of_N g))
    (dkc d) (djc d) 0 J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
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
