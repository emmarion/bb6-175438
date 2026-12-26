(* lin3xe3_walk: LEAN2 at a slot marker in front of the row's own unit (gap six P, train P, fee, word, saved gap).  Twin of lin3e766_lean.slot_lean
   with the lean's room overrun (scale P-1, window depth 2). *)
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
From L3 Require lin3e0_fastphi lin3d27_death lin3e24_coord lin3xe3_tow lin3xe3_num.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL KR valueAt passGaps rowIn AP.
Local Transparent valueAt passGaps.
Definition lean2Tail P (x:Z) (R:list run) : list run :=
 let D:=(tollL P-x)%Z in let o:=lin3xe3_num.overrun P x in
 lin3xe3_tow.lean2Runs (P-1) 0 (P-3) 2 (Z.to_N (3*D+14)) (N.of_nat (3+Z.to_nat (3*o-13))) (Z.to_N (Z.of_N (sixGap (P-1))-4*o+12)) R.
Definition lean2Rear P (x:Z) (fee:N) (R:list run) : list run := lean2Tail P x (runsA (P-1) (Some fee) R).
Lemma train_split P g R : 3<=P -> runsA P (Some g) R=trailRuns [sixGap (P-1)] (runsA (P-1) (Some g) R).
Proof.
 intro H. destruct P as [|[|p]];[lia|lia|]. replace (S (S p)-1) with (S p) by lia.
 cbn [runsA]. rewrite dtr_S. cbn [trRuns trailRuns]. do 3 f_equal. unfold sixGap. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
Lemma over_parity P x : 976<=P -> Z.even (lin3d27_death.Kd (P-3)-lin3xe3_num.overrun P x)=true.
Proof.
 intro B. destruct (lin3e24_coord.Kd_mod4 (P-3)) as [a A]. unfold lin3xe3_num.overrun. rewrite lin3xe3_num.six_val,A.
 replace (4*a-(4*(tollL P-x)+12-6*Z.of_N (LpN P)))%Z with (2*(2*a-2*(tollL P-x)-6+3*Z.of_N (LpN P)))%Z by lia.
 rewrite Z.even_mul. reflexivity.
Qed.
Theorem slot_lean2 d r u h fee sv R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> 976<=P -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (863*4^Z.of_nat P<=100*x)%Z -> (1000*x<=8656*4^Z.of_nat P)%Z -> dropAt d x (P-1) ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some fee,sv)] R
    (afterLean d r u h) (lean2Rear P x fee (runsB P sv R)).
Proof.
 intros P x V Big J Old Pay Lo Hi Band X G.
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 destruct (lin3xe3_num.band_facts P x Big Lo Hi) as (_ & F1 & F2 & _ & F4 & F5 & F6).
 pose proof (lin3xe3_num.six_val P) as Six. pose proof (lin3xe3_num.six_val (P-1)) as Six1.
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 assert (EK:P-3+2=P-1) by lia.
 pose proof (lin3xe3_tow.ascW_lean2 (dcl d) (dcl d) P (P-3) 2 0 X (rowIn d r u) G (passGaps d r u h) (sixGap P) [] (Some fee) sv [] R
   (sixGap (P-1)) (runsA (P-1) (Some fee) (runsB P sv R))) as W.
 cbv zeta in W. rewrite EK in W. specialize (W Ok Step S0 Ok Step S0 ltac:(lia) ltac:(lia) Cross).
 fold P in L,T. rewrite L,T in W. fold x in W. rewrite U in W.
 assert (EO:(4*(tollL P-x)+12-Z.of_N (sixGap P))%Z=lin3xe3_num.overrun P x) by reflexivity. rewrite EO in W.
 assert (Z0:(0<=x)%Z).
 { pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)). lia. }
 fold P in Y,Land. rewrite U in Y,Land.
 specialize (W ltac:(cbn [trailRuns runsZ];rewrite (train_split P fee _ ltac:(lia)),trailRuns_den;reflexivity) Z0).
 specialize (W Land Y ltac:(lia) F2 F4 F5 (over_parity P x Big) ltac:(rewrite Six1;exact F6)).
 rewrite <-(KR_KU P ltac:(lia)) in W.
 unfold afterLean,lean2Rear,lean2Tail,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
