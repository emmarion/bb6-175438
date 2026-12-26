From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e27_geo lin3e309_factors lin3e35_kap lin3e504_hist lin3e555_order lin3e663_drift lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w14_dec lin3ex7_c_w14_facts lin3ex7_pow lin3f01_guard lin3f18_sweep lin3f27_link lin3i20_start lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step lin3v23_rows lin3w14_rootg.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e257_measured lin3e504_hist lin3e663_drift lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e27_geo lin3e555_order lin3e259_index lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e223_place lin3e83_law lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f01_guard lin3e504_hist lin3e695_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e787_stop lin3f01_guard lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e663_drift.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f27_link lin3v19_hstep.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Theorem child_level_step_four3 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour -> seedGap k ->
 rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=3 ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w14_facts.childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3ex7_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v19_hstep.childOutH n z (21+4*q) (3*P+7) (4*PK k+9) (lin3v19_floor.resOf n) dst /\
  lin3v22_step.handOK n z (21+4*q) (3*P+7) (4*PK k+9).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta Sg First C12 Cq3 M2 EX EF T Ct G Last Start Nx.
 assert (K7:7<=k) by lia.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & St & S2 & _).
 exact (lin3v23_rows.child_step_four3_tie n0 z src Ek K4 Z1 Zc (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 (or_introl First) Cs Ta Sg
   First C12 M2 Cq3 St (lin3ex7_c_w14_dec.ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) (lin3ex7_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
Theorem seed_gap_odd k i : (7<=k)%nat -> 64<=pK k -> (lin3e671_law.rootDate k mod 2=1)%nat -> (i+1<=lin3e671_law.rootDate k/2)%nat ->
 lam2*2^35*lin3e309_factors.base_power k<=lin3e555_order.gainAt lam2 (lin3e671_law.rootDate k) i*(lin3i20_start.cL20*4096*Yq k 20 5) -> lin3f18_sweep.seedGap k.
Proof.
 intros K P Od I H. unfold lin3f18_sweep.seedGap. cbv zeta. intros _.
 pose proof (Nat.div_mod_eq (lin3e671_law.rootDate k) 2) as D. rewrite Od in D.
 pose proof (lin3w14_rootg.over_ap k (lin3e671_law.rootDate k) i K P ltac:(lia) H) as V.
 destruct (lin3e663_drift.reached_bar (lowD k 3) (due k 0%nat) (lin3e671_law.rootDate k) i ltac:(lia) V) as [_ W].
 assert (M:(markerAt 2 (lin3e671_law.rootDate k)=lin3e671_law.rootDate k/2+1)%nat).
 { unfold markerAt. cbn [Nat.eqb]. symmetry. apply (Nat.div_unique _ _ _ 0%nat);lia. }
 lia.
Qed.
Lemma gain_odd l u a : Z.of_nat u=2*a+3 -> 0<=a -> lin3e555_order.gainAt l u (Z.to_nat a)=(muL l*l)^a*l^3.
Proof.
 intros U A. unfold lin3e555_order.gainAt. replace (Z.of_nat (u-Z.to_nat a)) with (a+3) by lia. rewrite Z2Nat.id by exact A.
 rewrite Z.pow_mul_l,Z.pow_add_r by lia. ring.
Qed.
End WidthS.
