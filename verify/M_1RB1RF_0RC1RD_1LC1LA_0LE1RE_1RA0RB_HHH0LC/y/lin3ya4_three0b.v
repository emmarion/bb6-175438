(* lin3ya4_three0b (stage lin3ya4, written by work/lin3ya4/gen_three.py): THE CHILD'S SIZES WITHOUT THE TEST lin3e768_choose.extra k = false (row three unpaid at an even date makes it true).
   rearCap n z : the conclusion of lin3v22_cap.rear_grow.  Everything that asked for the test used it for that one inequality only:
   limit_room (lin3z07_cap), rear_limit (lin3z07_rows22), child_capR6, hand_winR6, hand_factsR6 (lin3w56_size): their proofs with rearCap as the premise.   No level cap. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e38_lvl lin3e41_tow lin3e584_row lin3e653_start lin3e668_law lin3e671_law lin3e699_guard lin3e714_train lin3e768_choose lin3f27_fold lin3f34_entry lin3v05_band lin3v06_coarse lin3v19_hbot lin3v22_cap.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e714_train.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e223_place lin3e35_kap lin3e699_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_entry lin3e584_row.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e768_choose lin3f34_entry lin3f27_fold lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f34_entry lin3v19_hbot.
Local Open Scope nat_scope.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
From L3 Require lin3ya4_cap0.
Lemma square_third P : (4*(16*P+40)+16)*(4*(16*P+40)+16)=4096*(P*P)+(176*128)*P+176*176.
Proof.
 replace (4*(16*P+40)+16) with (16*(4*P+11)) by lia.
 assert (E:(4*P+11)*(4*P+11)=16*(P*P)+88*P+121) by ring.
 revert E. generalize (P*P),(4*P+11). intros a b E.
 replace (16*b*(16*b)) with (16*(16*(b*b))) by ring. rewrite E. lia.
Qed.
Lemma rear_limit n z :
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let hi:=limit P+P+2+m/2 in let hi3:=hi+T*(P2+3)+x/2+3*P2+10 in
 let D:=dP (lin3e584_row.profile k (S z)) in
 k=z+7 -> lin3ya4_cap0.rearCap n z ->
 hi3+rowsGrow (rearRows k z)+3*D+Pnx D+40<=limit (PL k 3).
Proof.
 intros k C P P2 m x T hi hi3 D K E. unfold hi3,hi.
 pose proof E as RG. unfold lin3ya4_cap0.rearCap in RG. cbv zeta in RG. fold k C P P2 m x T D in RG.
 assert (Hq:8*lastTurn k+38<=2*(19+4*lastTurn k)) by lia.
 pose proof (lin3v22_cap.base_cap n z (19+4*lastTurn k) K Hq) as BC. cbv zeta in BC. fold k C P D in BC.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT1 & HT2 & HT3 & Hz & FL & _). cbv zeta in HF,HT1,HT2,HT3. fold D in HT1,HT2,HT3.
 destruct (lin3v06_coarse.dates_digits n z K) as (_ & CH & _). cbv zeta in CH. fold k C in CH.
 assert (C12:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 assert (M2:m/2<=m) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (E3:PL k 3=16*P+40) by (change (PL k 3) with (Pnx (Pnx (upperP k)));fold P;unfold Pnx;lia).
 unfold limit. rewrite !Nat.pow_2_r. rewrite E3.
 assert (FM:4^(5+z)*(2*P0K k+5)<=P0K k*(2*P0K k+5)) by (apply Nat.mul_le_mono_r;lia).
 rewrite (square_third P).
 replace ((4*P+16)*(4*P+16)) with (16*(P*P)+128*P+256) by ring.
 assert (PP:P*P=64*(P0K k*P0K k)+256*P0K k+256) by (rewrite EP;ring).
 replace (P0K k*(2*P0K k+5)) with (2*(P0K k*P0K k)+5*P0K k) in FM by ring.
 unfold Pnx in *.
 set (W2:=T*(4*P+8+3)) in *. set (RP:=(S (S (lastTurn k))-C)*(P+3)) in *.
 set (rg:=rowsGrow (rearRows k z)) in *. set (bh:=lin3v19_hbot.baseH n (19+4*lastTurn k)) in *.
 set (FT:=4^(5+z)*(2*P0K k+5)) in *. set (F:=4^(5+z)) in *. set (p0:=P0K k) in *. set (x2:=x/2) in *. set (m2:=m/2) in *.
 set (PPv:=P*P) in *. set (ppv:=p0*p0) in *.
 clearbody W2 RP rg bh FT F p0 x2 m2 D m C PPv ppv P.
 clear -RG BC CH C12 M2 HF HT3 FM PP EP. lia.
Qed.
