From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e108_end lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e9_unit lin3e15_ucls lin3e108_tow lin3e108_l1 lin3e672_budget.
Import ListNotations.
From L3 Require Import lin3e594_pass lin3e664_solid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL KR valueAt passGaps rowIn AP.
Local Transparent valueAt passGaps.
Definition slotChild P x H K R :=
 let D:=(tollL P-x)%Z in
 leanRuns K (P-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N H-4*D-12)) R.
Theorem slot_lean d r u h K R H0 :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> (4096<=H0)%N -> (KR P+tollL P <= Z.of_N H0)%Z -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[H0],None,None)] R
    (afterLean d r u h) (slotChild P x H0 K R).
Proof.
 intros P x V H Bound J Old Pay B Band X G.
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (H0) [] None None [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T. rewrite L,T in W. fold x in W.
 assert (Z0:(0<x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 pose proof (KR_UKg P ltac:(lia)) as Q.
 specialize (W (Z.lt_le_incl _ _ Z0) Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,slotChild,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
