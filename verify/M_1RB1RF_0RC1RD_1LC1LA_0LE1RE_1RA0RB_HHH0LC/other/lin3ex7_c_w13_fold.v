From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e668_law lin3e670_initial lin3e671_law lin3e699_guard lin3e705_end lin3e705_gate lin3e714_train lin3e83_law lin3ex7_c_w12_level lin3ex7_pow lin3f27_fold lin3f27_link lin3i22_rear lin3i42_link lin3i45_band lin3i48_level lin3i48_shape lin3r_rules lin3v05_end lin3v11_tielevel lin3v16_mfour lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg lin3w13_rootg lin3x01_last.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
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
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e705_gate lin3i45_band.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation profile := lin3e584_row.profile.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Open Scope nat_scope.
Definition rowFs U2 U3 U4 us z : list lin3i42_link.gfront :=
 (lin3w12_rowg.frontOf (lin3ex7_c_w12_level.slotOf U2),3)::(lin3w12_rowg.frontOf (lin3ex7_c_w12_level.slotOf U3),3)::(lin3ex7_c_w12_level.fronts U4 us 0,3)::
 lin3w12_guards.aboveF (fun i=>(lin3ex7_c_w12_level.fronts U4 us i,3)) z.
Lemma last_front U2 U3 U4 us z f0 : lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 -> fst (List.last (rowFs U2 U3 U4 us z) f0)=lin3f27_link.F1.
Proof.
 intro Fl. unfold rowFs. rewrite !lin3i48_level.last_cons.
 pose proof (lin3w12_guards.aboveF_last (fun i=>(lin3ex7_c_w12_level.fronts U4 us i,3)) z) as La. cbv beta in La.
 refine (eq_trans (f_equal fst La) _). exact Fl.
Qed.
Theorem wide_window n z : level n=z+7 ->
 dP (profile (level n) (S z))+39<=lin3x01_last.loWF n z /\
 lin3x01_last.hiWF n z+lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)+4<=lin3e714_train.limit (Pnx (upperP (level n))).
Proof.
 intro K. split.
 - destruct (lin3w11_size.stop_sizes n z (lin3v16_mfour.qeWF n) (18+4*lastTurn (level n)+4) (S (S (lastTurn (level n)))) K ltac:(clear;lia) ltac:(clear;lia)) as (A & _).
   + unfold lin3v16_mfour.qeWF,lin3v16_mfour.uWide,lin3e705_gate.tailPairs,lin3e705_gate.tailWait. cbv zeta.
     replace (18+4*S (lastTurn (level n))) with (18+4*lastTurn (level n)+4) by (clear;lia).
     generalize (turnsLeft (S n) (18+4*lastTurn (level n)+4)*(PK (level n)+3)). clear. intros. lia.
   + unfold lin3v16_mfour.qeWF,lin3v16_mfour.uWide,lin3e705_gate.tailPairs,lin3e705_gate.tailWait. cbv zeta.
     replace (18+4*S (lastTurn (level n))) with (18+4*lastTurn (level n)+4) by (clear;lia).
     generalize (turnsLeft (S n) (18+4*lastTurn (level n)+4)*(PK (level n)+3)). clear. intros. lia.
   + unfold lin3x01_last.loWF. revert A. generalize (dP (profile (level n) (S z))) (lin3v16_mfour.qeWF n). clear. intros. lia.
 - pose proof (lin3x01_last.wide_high n z K) as H. cbv zeta in H. pose proof (lin3w03_size.grow_rows n z K) as G. cbv zeta in G.
   pose proof (lin3w03_size.limit_up (level n) z K) as L. unfold lin3x01_last.hiWF. cbv zeta.
   change (dP (lowD (level n) 3)) with (upperP (level n)) in H.
   assert (T:2*lin3e714_train.limit (upperP (level n))<=lin3e714_train.limit (Pnx (upperP (level n)))).
   { unfold lin3e714_train.limit. replace (4*Pnx (upperP (level n))+16) with (2*(2*(4*upperP (level n)+16)-8)) by (unfold Pnx;lia).
     generalize (upperP (level n)). clear. intro p. rewrite !Nat.pow_2_r. nia. }
   revert H G L T. generalize (lin3v16_mfour.qeWF n+lin3f27_link.rowGrow (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (S (lin3e671_law.rootDate (level n))) (S (S (lastTurn (level n))))).
   generalize (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)) (dP (profile (level n) (S z))) (lin3e714_train.limit (upperP (level n))) (lin3e714_train.limit (Pnx (upperP (level n)))).
   clear. intros. lia.
Qed.
Theorem empty_rows n z X F U2 U3 U4 us : 7<=level n -> level n=z+7 -> pK (level n)=X -> Z.of_nat (finalK (level n))=F ->
 levelT (level n) z X F U2 U3 U4 us=true ->
 lin3v11_tielevel.okL2 10%Z (Pnx (upperP (level n))) (lin3f27_link.F1,3) (lin3x01_last.loWF n z) (lin3x01_last.hiWF n z)
  (lin3i48_shape.rowsOf (level n) z) (rowFs U2 U3 U4 us z).
Proof.
 intros K Kz EX EF T. destruct (wide_window n z Kz) as (A & B).
 apply (lin3w03_size.all_okL2 _ _ _ _ _ _ _ (lin3ex7_c_w12_level.level_rows (level n) z X F U2 U3 U4 us K Kz EX EF T lin3f27_link.F1)).
 - rewrite lin3i48_shape.rows_len,(lin3i48_shape.scale_top (level n) z). exact A.
 - exact B.
Qed.
Theorem fold_empty_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3i45_band.wideFour k q -> lin3e670_initial.rootEmpty k C -> C mod 4=2 ->
 pK k=X -> (64<=X)%Z -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb W E M4 EX X64 EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 pose proof (lin3w13_rootg.zero_wide k K ltac:(rewrite EX;exact X64) W) as Pos.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 exact (lin3x01_last.empty_step_two n0 z src (rowFs U2 U3 U4 us z) Kz K4 Z1 Zb W E M4 Pos Tl
   (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K Kz EX EF T) (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (empty_rows n z X F U2 U3 U4 us K Kz EX EF T) (last_front U2 U3 U4 us z _ Fl) Start Nx).
Qed.
End WidthS.
