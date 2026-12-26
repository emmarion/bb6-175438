From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3e15_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val lin3e17_word lin3e17_abs lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend lin3e35_hcr lin3e35_kap lin3e35_wok lin3e28_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land lin3e774_tail lin3e774_path lin3e772_res lin3e775_bill lin3e775_short lin3e775_end lin3e775_finish lin3e775_drop lin3e775_base lin3v04_land lin3v04_base lin3e108_end lin3e772_index lin3e767_cross lin3e40_w4.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
(* the closing token that drops to the word q = P-1 in front of a whole train P, reaches the first marker (0 <= Y) and
   switches there (2Y < 4^P): it runs through the whole train.  x is the token at scale P, Y = 33*4^P - chargeAt P x. *)
Definition mergeAim ka x := 33*scale (PK ka)-chargeAt (PK ka) x.
Lemma scaleP ka : (3<=ka)%nat -> exists q,PK ka=S q /\ (2<=hK ka<q)%nat /\ (3*hK ka+4<=PK ka)%nat /\ (100<=q)%nat.
Proof.
 intro K. pose proof (h_bd ka K) as Hh. pose proof (P_l ka K) as PL. unfold lK in PL.
 pose proof (LpN_lin (ka-1)) as Hl. exists (PK ka-1)%nat. lia.
Qed.
Theorem token_aim ka x : (3<=ka)%nat ->
 let P:=PK ka in let q:=(P-1)%nat in let def:=4*(UKg P-x)+12-6*Z.of_N (LpN P) in
 forall T,reserve q T=UKg q-def -> T+scale (S q)=mergeAim ka x.
Proof.
 intros K P q def T E. destruct (scaleP ka K) as (r & R & H & _ & B). fold P in R.
 assert (Q:q=r) by (unfold q;lia).
 unfold reserve in E. rewrite (UKg_gen q ltac:(lia)) in E.
 unfold def in E. rewrite (UKg_gen P ltac:(lia)) in E.
 pose proof (kap_K ka K) as A. fold P in A. rewrite A in E.
 pose proof (kap_kapG q) as Kq. rewrite Kq in E.
 unfold mergeAim,chargeAt. fold P.
 pose proof (pow4_L q) as Sq. pose proof (pow4_L P) as Sp.
 fold (scale (S q)) in Sq. fold (scale (S P)) in Sp. rewrite scaleS in Sp.
 replace (S q) with P in * by lia. replace (Z.of_nat P) with (Z.of_nat q+1) in * by lia. lia.
Qed.
Theorem through_switch ka x w G :
 let P:=PK ka in let q:=(P-1)%nat in let h:=hK ka in let Y:=mergeAim ka x in
 (3<=ka)%nat -> x mod mZ h=clK ka -> 0<=Y -> 2*Y<scale P ->
 okG w -> length w=q -> (1<=idx w)%N -> (6<=G)%N -> aim w G=Y -> through h q P w G.
Proof.
 intros P q h Y K Mod Pos Low Ok Len Idx HG A.
 destruct (scaleP ka K) as (r & R & H & H3 & B). fold P h in R,H,H3.
 assert (Q:q=r) by (unfold q;lia). clearbody q. subst r.
 destruct (base_seed ka x 33 K Mod) as (Dg & Gd). fold P h in Dg,Gd.
 change (33*scale P-chargeAt P x) with Y in Dg,Gd.
 destruct (Gd Pos) as (_ & _ & S1 & _ & En).
 destruct (base_seed ka x 34 K Mod) as (_ & Gd2). fold P h in Gd2.
 pose proof (scale_pos P) as SP.
 assert (Y2:34*scale P-chargeAt P x=Y+scale P) by (unfold Y,mergeAim;fold P;ring).
 rewrite Y2 in Gd2. destruct (Gd2 ltac:(lia)) as (_ & _ & S2 & _).
 assert (Sc:256<=scale P).
 { change 256 with (scale 4). unfold scale. apply Z.pow_le_mono_r;lia. }
 destruct S1 as (H2 & _ & Size & M4 & _).
 destruct (entry_land q (S P) (Z.to_N Y) ltac:(lia) M4) as [Z0 F];[|exact En|].
 { apply N2Z.inj_lt. rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia. fold (scale (S q)). rewrite <-R. change (Z.of_N 4) with 4. lia. }
 rewrite Z2N.id in F by lia.
 assert (Hit:Land q (aim w G) Z0) by (rewrite A;exact (landF_ok q Y _ ltac:(lia) F)).
 destruct (Land_props q _ _ ltac:(lia) Hit) as (Ok0 & Lz & Iz & V).
 rewrite R at 1. apply (absorb_one h q q w G Z0 ltac:(lia) Ok Len Idx HG Hit).
 rewrite <-R. rewrite <-R in Lz.
 set (G1:=(6*LpN q-4)%N).
 pose proof (LpN_ge5 q ltac:(lia)) as L5.
 assert (A1:aim Z0 G1=4*Y-2*scale (S q)).
 { rewrite <-A. unfold aim in V |- *. unfold G1. pose proof (pow4_L q) as E. fold (scale (S q)) in E. lia. }
 rewrite <-R in A1.
 assert (C:clock P Y 1 q (aim Z0 G1)).
 { rewrite A1,R. apply (next_clock _ _ 0 q). rewrite <-R. apply first_clock. lia. }
 pose proof (far_enough _ _ _ _ _ _ Dg C ltac:(lia) ltac:(lia)) as Far. unfold marginSize in Far.
 destruct (switch_run P Z0 G1 ltac:(lia) Ok0 Lz Iz ltac:(unfold G1;lia) ltac:(lia)) as (D & U & Bk & Jump).
 rewrite A1 in U. rewrite (scaleS P) in U.
 destruct (top_ok P ltac:(lia)) as (KW & LW & _ & IW).
 set (g:=(G1-debit P Z0)%N) in *. set (W:=topWord P) in *.
 assert (Comp:complete h q P (Z.to_N (4*Y-2*scale P+4*scale P))).
 { apply (narrow_laterE P h (Y+scale P) 1 q P _ 1 ltac:(lia) S2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
   - rewrite R,(scaleS q) in *. pose proof (scale_pos q). lia.
   - rewrite (scaleS P). lia.
   - lia.
   - rewrite (scaleS (S q)),<-R. change (scale 1) with 4. ring. }
 destruct Comp as (CL0 & u & Nu & Form).
 set (T2:=Z.to_N (4*Y-2*scale P+4*scale P)) in *.
 assert (J:aim W g=Z.of_N T2) by (unfold T2;rewrite Z2N.id by lia;exact U).
 pose proof (absF_CL q P _ W g (Ev W) ltac:(lia) ltac:(unfold g;lia) J CL0) as Run.
 set (Zf:=ZF q P T2) in *.
 assert (EvEq:absT (Ev W) g (dtsN q)=absT (Ev Z0+scale (S P)) G1 (dtsN q)).
 { clear -U A1 B D. assert (X:exists r,q=S r) by (exists (q-1)%nat;lia). destruct X as (r & ->).
   cbn [dtsN absT]. unfold aim in U,A1. rewrite (scaleS P). f_equal. lia. }
 pose proof (e17_absorb P W g _ _ _ false 0inf 0 0inf ltac:(lia) KW LW IW Run)
   as (Kf & Lf & If0 & Vf & _).
 rewrite dtsN_length in Lf.
 exists u,Zf. split;[exact Nu|]. split;[exact Form|]. split;[exact Kf|].
 split;[exact Lf|]. split;[exact If0|]. split;[exact (eq_trans Vf EvEq)|].
 intros l c rr.
 destruct (e17_absorb P W g _ _ _ false l (3*N.to_nat (lowering P Z0)+c)%nat rr ltac:(lia) KW LW IW Run)
    as (_ & _ & _ & _ & b & Cost & Path).
 exists b. split.
 - assert (X:exists r,q=S r) by (exists (q-1)%nat;lia). destruct X as (r & ->).
   cbn [dtsN absQ] in Cost |- *. unfold g in Cost. lia.
 - exact (evstep_trans _ _ _ _ (Jump l c _) Path).
Qed.
Lemma even_switch q n Y : (2<=q+n)%nat -> evenValue q n false (Y+scale (S q))=evenValue q n true Y.
Proof.
 intro H. unfold evenValue,afterValue. change (hdd false) with 1%nat. change (hdd true) with 0%nat.
 assert (E:scale n*scale (S q)=64*scale (q+n-2)).
 { rewrite <-scale_add. replace (n+S q)%nat with (S (S (S (q+n-2)))) by lia. rewrite !scaleS. ring. }
 change (Z.of_nat 1) with 1. change (Z.of_nat 0) with 0.
 replace (scale n*(Y+scale (S q)+6*Z.of_N (LpN n)-6)) with (scale n*(Y+6*Z.of_N (LpN n)-6)+scale n*scale (S q)) by ring.
 rewrite E. ring.
Qed.
Theorem finish_through p h q n T Y w G c v :
 (2<=h)%nat -> (h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat -> (6<=G)%N -> aim w G=Y -> through h q n w G ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T true Y i m /\ forall g l rr,(4100<=g)%N ->
 live n true w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Hn Size Big Cap HG A (u & W & Nu & Form & Ok & Len & Id & Val & Run) B.
 destruct (Run 0inf c 0inf) as (b & C & _).
 assert (Cost:Z.of_nat b+Z.of_N (cellsW W)+1=Z.of_N (qK (n-1))-T-2*Z.of_nat q-2).
 { rewrite absQ_G in C by lia. lia. }
 assert (Enough:(62<=N.of_nat b)%N).
 { pose proof (cellsW_le3 W) as U. rewrite Len in U. rewrite absQ_G in C by lia.
   pose proof (qK_ge (n-1)) as F. pose proof (p4_le h (n-1)%nat ltac:(lia)) as R.
   clear -U F R C Size H Hn Cap. lia. }
 subst W.
 destruct (variable_end p h false u b 4100 0inf 0inf (q+n) H Size Nu Len Cap Enough ltac:(clear;lia))
   as (Nf & Lf & O & _).
 exists (idx (wEof false (u++repCA (h-1)))),(N.of_nat b+9)%N. split.
 - assert (Bl:bill q n T false (Y+scale (S q)) (idx (wEof false (u++repCA (h-1)))) (N.of_nat b+9)).
   { refine (bill_exact q n T false (Y+scale (S q)) (u++repCA (h-1)) (N.of_nat b) Nf Lf O _ _).
     - rewrite Val,absT_G by lia. unfold aim in A. unfold afterValue. rewrite <-A. unfold scale. f_equal. f_equal. ring.
     - change (Z.of_nat (hdd false)) with 1. rewrite nat_N_Z. exact Cost. }
   unfold bill in Bl |- *. rewrite even_switch in Bl by lia. exact Bl.
 - intros g l rr M.
   destruct (Run (ls l [2%nat;Z.to_nat v]) c (Dd *> [S0]^^(N.to_nat g) *> rr)) as (a & Price & Path).
   assert (a=b) by (clear -Price C;lia). subst a.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (variable_end p h false u b g (ls l [2%nat;Z.to_nat v]) rr (q+n) H Size Nu Len Cap Enough M)))).
Qed.
