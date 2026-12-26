(* lin3exi_walk (exploration): LEAN at a slot marker in front of the row's own unit (gap six P, train P, fee, word, saved gap).
   Twin of lin3e766_lean.slot_lean: the big plain gap is replaced by six P with ANY fee and saved gap behind it.  The room asked is exactly 4 D + 12 <= six P (D = toll - x),
   i.e. overrun <= 0; the drop scale K is a variable. *)
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e108_end lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3b1_jump lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e9_unit lin3e15_ucls lin3e12_place lin3e12_ret lin3e20_zone lin3e108_tow lin3e108_l1 lin3e672_budget lin3e525_tick.
Import ListNotations.
From L3 Require Import lin3e594_pass lin3e664_solid.
From L3 Require lin3e766_lean lin3e0_fastphi lin3d27_death lin3e24_coord lin3xe3_tow lin3xe3_num.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL KR valueAt passGaps rowIn AP.
Local Transparent valueAt passGaps.
Definition leanRear P (x:Z) K (a b:option N) (R:list run) : list run := lin3e766_lean.slotChild P x (sixGap P) K (runsA P a (runsB P b R)).
Theorem slot_leanU d r u h K a b R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> 976<=P -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> (lin3xe3_num.overrun P x<=0)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],a,b)] R
    (afterLean d r u h) (leanRear P x K a b R).
Proof.
 intros P x V Big J Old Pay B Rm Band X G.
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (lin3xe3_num.six_val P) as Six.
 assert (H:(4096<=sixGap P)%N).
 { destruct (lin3xe3_num.scales P Big) as (w & _ & A & B0 & _). lia. }
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (sixGap P) [] a b [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T. rewrite L,T in W. fold x in W.
 assert (Z0:(0<x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 unfold lin3xe3_num.overrun in Rm.
 specialize (W (Z.lt_le_incl _ _ Z0) Land Y H ltac:(rewrite U;lia) ltac:(rewrite U;lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,leanRear,lin3e766_lean.slotChild,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
