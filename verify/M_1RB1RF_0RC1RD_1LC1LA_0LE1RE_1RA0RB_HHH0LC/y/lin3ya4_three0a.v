(* lin3ya4_three0a (stage lin3ya4, written by work/lin3ya4/gen_three.py): THE CHILD'S SIZES WITHOUT THE TEST lin3e768_choose.extra k = false (row three unpaid at an even date makes it true).
   rearCap n z : the conclusion of lin3v22_cap.rear_grow.  Everything that asked for the test used it for that one inequality only:
   limit_room (lin3z07_cap), rear_limit (lin3z07_rows22), child_capR6, hand_winR6, hand_factsR6 (lin3w56_size): their proofs with rearCap as the premise.   No level cap. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e41_tow lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e699_guard lin3e714_train lin3e768_choose lin3f27_fold lin3f34_entry lin3v05_band lin3v06_coarse lin3v19_hbot lin3v22_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3v22_cap.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalCall := lin3e668_law.finalCall.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rearRows := lin3f34_entry.rearRows.
Local Notation baseH := lin3v19_hbot.baseH.
Local Notation upperP := lin3e223_place.upperP.
Local Transparent lin3f27_link.rowGrow lin3e668_law.finalCall lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
From L3 Require lin3ya4_cap0.
Lemma square_next T : (4*S (Pnx T)+16)*(4*S (Pnx T)+16)=256*(T*T)+1664*T+2704.
Proof.
 replace (4*S (Pnx T)+16) with (4*(4*T+13)) by (unfold Pnx;lia).
 assert (E:(4*T+13)*(4*T+13)=16*(T*T)+104*T+169) by ring.
 revert E. generalize (T*T),(4*T+13). intros a b E.
 replace (4*b*(4*b)) with (16*(b*b)) by ring. rewrite E. lia.
Qed.
Lemma limit_room n z :
 let k:=level n in let Ct:=Pnx (dP (profile k (S z+(k-7-z)))) in
 k=z+7 -> lin3ya4_cap0.rearCap n z ->
 yhiOf n z+2*Ct+4<=lin3e714_train.limit (S Ct).
Proof.
 intros k Ct K E. unfold yhiOf,Ct. cbv zeta. fold k.
 replace (S z+(k-7-z)) with (S z) by lia.
 pose proof E as RG. unfold lin3ya4_cap0.rearCap in RG. cbv zeta in RG. fold k in RG.
 assert (Hq:8*lastTurn k+38<=2*(19+4*lastTurn k)) by lia.
 pose proof (base_cap n z (19+4*lastTurn k) K Hq) as BC. cbv zeta in BC. fold k in BC.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT1 & HT2 & _ & Hz & FL & _). cbv zeta in HF,HT1,HT2.
 destruct (lin3v06_coarse.dates_digits n z K) as (_ & CH & _). cbv zeta in CH. fold k in CH.
 assert (C12:4*finalCall (rootDate k)<=rootDate k).
 { unfold lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (rootDate k-12) 4) as D.
   revert D. generalize ((rootDate k-12)/4),((rootDate k-12) mod 4). intros. lia. }
 assert (M2:finalCall (rootDate k)/2<=finalCall (rootDate k)) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (EP:upperP k=8*P0K k+16) by (unfold lin3e223_place.upperP,Pnx,PK;lia).
 set (T:=dP (profile k (S z))) in *.
 assert (FP:4^(5+z)<=4^(5+z)*(2*P0K k+2)).
 { rewrite <-(Nat.mul_1_r (4^(5+z))) at 1. apply Nat.mul_le_mono_l. lia. }
 unfold lin3e714_train.limit. rewrite !Nat.pow_2_r.
 replace (4*upperP k+16) with (32*P0K k+80) by lia.
 assert (PP:(32*P0K k+80)*(32*P0K k+80)<=T*T) by (apply Nat.mul_le_mono;lia).
 assert (TT:1024*T<=T*T) by (apply Nat.mul_le_mono_r;lia).
 rewrite (square_next T).
 unfold Pnx in *.
 set (C:=rootDate k) in *. set (m:=finalCall C) in *. set (x:=horizonX k) in *.
 set (W2:=S (m-x)*(4*upperP k+8+3)) in *. set (RP:=(S (S (lastTurn k))-C)*(upperP k+3)) in *.
 set (rg:=rowsGrow (rearRows k z)) in *. set (bh:=baseH n (19+4*lastTurn k)) in *.
 set (FT:=4^(5+z)*(2*P0K k+2)) in *. set (F:=4^(5+z)) in *. set (p0:=P0K k) in *. set (x2:=x/2) in *. set (m2:=m/2) in *.
 set (TTv:=T*T) in *. set (PPv:=(32*p0+80)*(32*p0+80)) in *.
 clearbody W2 RP rg bh FT F p0 x2 m2 T m C TTv PPv.
 clear -RG BC CH C12 M2 FP HT1 HT2 EP PP TT. lia.
Qed.
