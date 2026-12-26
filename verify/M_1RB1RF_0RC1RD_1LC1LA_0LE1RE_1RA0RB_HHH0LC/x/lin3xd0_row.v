From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e775_budget lin3e775_path lin3e775_seed lin3e775_walk lin3e776_enough lin3xd0_contact.
From L3 Require Import lin3e15_ucls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e276_trail.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz lin3e223_place lin3e280_gap lin3e672_lean lin3e774_residue lin3e38_lvl lin3e257_measured.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lowStart := lin3e775_seed.lowStart.
Local Notation shortToken := lin3e775_walk.shortToken.
Local Notation shortCost := lin3e775_walk.shortCost.
Definition shortScan d r rs :=
 let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 tested (dcl d) P (dlo d) (AP P) r rs /\ 0<=x.
Lemma cross_short d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in let x:=lastPaid P r rs in
 shortScan d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b (L-ue (dcl d))%N /\ (ue (dcl d)<=4096)%N /\
 contactData P x (sixGap P-ue (dcl d)) a b /\ left_labels P rs r s n Bs.
Proof.
 intros P L x (D & Reg & Gap & Paid & _) S0 R.
 pose proof D as (HP & _ & Cl & LO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J).
 assert (K4:(4<=P)%nat) by (destruct Reg as [T _];unfold P;lia).
 fold P in Gap,Paid,J.
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 fold P in Q,X,Z0,V. change (last (newL P r rs) 0) with x in X,Z0.
 rewrite <-R in V.
 destruct Cl as (OK & Run & Bound).
 destruct (crossU_last (dcl d) P (gapsOf P rs) L s n G OK Run ltac:(lia) ltac:(lia) S0 V)
   as (Bs & a & b & HX & Hs1 & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite R in ERe,EU,EBl. rewrite Q in EBl. rewrite X in ERe,EU.
 assert (HL6:(126<=6*LpN P)%N) by (clear - K4;destruct P as [|[|p]];[lia|lia|];rewrite !LpN_S;pose proof (LpN_pos p);lia).
 assert (EL6:L=(6*LpN P)%N) by (unfold L;rewrite lin3e0_fastphi.LpF_eq;reflexivity).
 exists Bs,a,b. split;[exact HX|]. split;[clear - Bound;lia|]. split.
 - change (sixGap P) with L. split;[exact Hs1|]. split;[rewrite EL6;clear - Bound HL6;lia|].
   split;[|exact EU]. unfold gz in ERe. revert ERe. rewrite EL6.
   generalize (bOf (S P) a). revert HL6 Bound. generalize (LpN P),(ue (dcl d)). clear. intros. lia.
 - unfold left_labels. rewrite EBl,<-(KR_KU P ltac:(lia)). reflexivity.
Qed.
Definition shortG (P:nat) (x:Z) : N := Z.to_N (shortToken P P (lowStart P x)-2).
Definition shortR (P:nat) (x:Z) (g:N) : N := Z.to_N (Z.of_N g-4-shortCost P P (lowStart P x)).
Definition shortB (P:nat) (x:Z) (g:N) (R:list run) : list run :=
 trailRuns [Z.to_N (KR P+4-3*x);shortG P x] (sRuns (WOv (2*P+3))++(S0,shortR P x g)::R).
Theorem short_row ka w r rs g R :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> shortScan d r rs -> x mod mZ (dh d)=dc d -> lin3xd0_contact.shortBand P x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (shortB P x g R).
Proof.
 intros d P x K Scan Md Band Fee X Y s n Sn E B l F.
 pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (cross_short d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & Cr & E0 & CD & Labels).
 fold P in Cr,CD,Labels. fold x in CD.
 destruct (lin3xd0_contact.root_short ka x a b (ue (dcl d)) K Md E0 Band CD) as (Neg & Y0 & V6 & Sh).
 change (PL ka 1) with P in Neg,Y0,V6,Sh.
 set (T:=lowStart P x) in *. set (v:=KR P-3*x+6) in *.
 pose proof Sh as (i & m & Bill & _). replace (P+(P-P))%nat with P in Bill by (clear;lia).
 pose proof (lin3e775_budget.small_cost P P P T i m ltac:(clear;lia) Bill) as Small.
 unfold lin3e776_enough.enoughSlot in Fee. pose proof (scale_pos P) as X0.
 assert (Hg:(4100<=g)%N) by (clear - Fee X0;nia).
 assert (Room:shortCost P P T<=Z.of_N g-4) by (clear - Small Fee;lia).
 destruct (lin3e775_path.reach_walk P s n Y _ Bs a b _ P T v Cr (le_n _) V6 Sh g l R Hg
   ltac:(replace (P+(P-P))%nat with P by (clear;lia);exact Room)) as (Ge & Tok & Run).
 replace (P+(P-P))%nat with P in Tok,Run by (clear;lia).
 exists (Z.to_N v::Bs),(Z.to_N (shortToken P P T)),
   (sRuns (WOv (2*P+3))++(S0,Z.to_N (Z.of_N g-4-shortCost P P T))::R). split.
 - cbn [btoks ls flat_map]. rewrite denZ_cons,denA_some by (pose proof (proj1 Reg);lia).
   exact Run.
 - split;[exact Ge|]. split;[lia|].
   replace (Z.to_N (Z.of_N g-4-shortCost P P T)) with (shortR P x g) by reflexivity.
   replace (Z.to_N (shortToken P P T)-2)%N with (shortG P x) by (unfold shortG;fold T;lia).
   set (W:=sRuns (WOv (2*P+3))++(S0,shortR P x g)::R).
   assert (EX0:X=Z.of_N (bigToken s n)) by (unfold bigToken;clear - E;lia).
   rewrite EX0,N2Z.id.
   pose proof (restore_row P r rs s n Bs (Z.to_N v) (trailRuns [shortG P x] W) Labels) as RR.
   rewrite trailRuns_den in RR. rewrite gapsR_cons. refine (eq_trans RR _).
   unfold restored,shortB. rewrite !denZ_cons. fold W. cbn [runsZ runsA runsB].
   rewrite !trailRuns_den,trailR_app.
   replace (Z.to_N v-2)%N with (Z.to_N (KR P+4-3*x)) by (unfold v;clear;lia). reflexivity.
Qed.
