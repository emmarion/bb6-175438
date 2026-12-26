From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e772_res lin3x10_even lin3x10_merge lin3x10_win.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e108_end lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b2_rle lin3m2_ahalf lin3r13_psi lin3e9_inv lin3e17_ret lin3e20_zone lin3e27_merge lin3e28_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e9_unit lin3e15_ucls lin3e672_budget lin3b1_jump lin3s7_blk.
Import ListNotations.
From L3 Require Import lin3e594_pass lin3e664_solid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL KR valueAt passGaps rowIn AP.
Local Transparent valueAt passGaps.
Local Open Scope nat_scope.
Definition lowPrice P K x : Z := (lin3e108_end.UKg K-(tollL P-x))%Z.
Definition evenRest P K x : Z := (6*Z.of_N (LpN P)-4-KR K+4*lowPrice P K x)%Z.
Definition mergeOffset P K x : Z := lin3e772_res.offset K false (KR K) (evenRest P K x+6).
Definition wordCost K z : Z :=
 (128*4^Z.of_nat K*z+lin3e27_merge.PEc (S K) (KR K) false-lin3r13_psi.psi (FE (PEof K) tE) 0
  +Z.of_nat (lin3m2_ahalf.cOv (PEof K)))%Z.
Definition mergeGap K z : Z := ((128*4^Z.of_nat K+1)*z+lin3e27_merge.OGc (S K) (KR K) false+(KU K-KR K)-6)%Z.
Definition mergeDrop d x g K : Prop :=
 let P:=dP d in let r:=evenRest P K x in let D:=mergeOffset P K x in
 P=S K /\ 2<=K /\ (4096<=6*LpN K)%N /\ dropAt d x K /\
 (0<=r)%Z /\ lin3x10_even.EvLand K (Z.to_N r) /\
 (8*(Z.of_nat K+2)<=D)%Z /\ (15*D<=112*4^Z.of_nat K)%Z /\
 (exists ent k0 jw,lin3e28_merge.mwin ent K k0 jw (Z.to_N (D mod 4^Z.of_nat (S (S jw))))=true) /\
 (4100<=Z.of_N g)%Z /\ (wordCost K (r+6)<=Z.of_N g-4)%Z.
Definition mergeDebris P K x g (R:list run) : list run :=
 trailRuns [Z.to_N (3*(tollL P-x)+12);Z.to_N (mergeGap K (evenRest P K x+6))]
  (sRuns (lin3m2_ahalf.WOv (PEof K))++(S0,Z.to_N (Z.of_N g-4-wordCost K (evenRest P K x+6)))::R).
Theorem slot_lean_merge d r u h K g b R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> mergeDrop d x g K ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,b)] R
    (afterLean d r u h) (mergeDebris P K x g (runsB P b R)).
Proof.
 intros P x V J Old Pay B MD X G.
 destruct MD as (EP & K2 & L4 & (M & Y & Land) & R0 & L2 & Lo & Hi & (ent & k0 & jw & W0) & G1 & G2).
 fold P in EP,M,Y,Land,R0,L2,Lo,Hi,W0,G2. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0':(ue (dcl d)<=4096)%N) by lia.
 assert (U:lin3e108_end.UKg P=tollL P) by exact (UKg_C P).
 destruct (lin3x10_win.even_merge_at K (evenRest P K x) ent k0 jw K2 R0 L2 Lo Hi W0) as (s3 & n3 & rho & nE & Out & EM & V1 & V2).
 destruct (lin3x10_win.fee_room K s3 n3 rho nE g _ EM V2 G1 ltac:(unfold wordCost in G2;lia)) as [Rm Rest].
 assert (Six:sixGap P=(6*LpN P)%N) by (unfold sixGap;rewrite lin3e0_fastphi.LpF_eq;reflexivity).
 assert (LL:(LpN K<=LpN P)%N) by (rewrite EP,LpN_S;lia).
 assert (Ez:(Z.of_N (sixGap P)-4-KR K+4*(lin3e108_end.UKg K-(lin3e108_end.UKg P-x)))%Z=evenRest P K x)
  by (unfold evenRest,lowPrice;rewrite Six,U;lia).
 pose proof (lin3x10_merge.ascW_lean_merge (dcl d) (dcl d) K X (rowIn d r u) G (passGaps d r u h) (sixGap P) g b [] R s3 n3 rho nE
    Ok Step S0' Ok Step S0' K2 L4) as W.
 cbv zeta in W. rewrite <-EP in W. specialize (W Cross).
 fold P in L,T. rewrite L,T in W. fold x in W.
 assert (Z0:(0<x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 rewrite Ez in W. rewrite <-EP in EM.
 specialize (W (Z.lt_le_incl _ _ Z0) Land Y ltac:(rewrite Six;lia) ltac:(rewrite U;lia) R0 Out EM ltac:(lia) Rm).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 replace (3*rho+nE+3)%N with (Z.to_N (mergeGap K (evenRest P K x+6))) in W by (unfold mergeGap;lia).
 replace (lin3x10_merge.restE K g rho) with (Z.to_N (Z.of_N g-4-wordCost K (evenRest P K x+6))) in W by (unfold wordCost;lia).
 unfold afterLean,mergeDebris,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
