From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e41_fin lin3e41_tow lin3e565_seed lin3e565_tail lin3e566_law lin3e570_row lin3e572_depth lin3e572_real lin3e597_fund lin3e641_early lin3e642_pay lin3e653_start lin3e729_inner lin3e766_base lin3e767_four lin3e767_shift lin3e768_choose lin3e768_test lin3e769_both lin3e769_high lin3e769_paid.
From Coq Require Import String List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop lin3e729_inner.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e570_row lin3e642_pay lin3e572_real lin3e565_seed lin3e565_tail lin3e641_early lin3e572_depth lin3e566_law lin3e41_fin lin3e597_fund lin3e653_start.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input beforeTwo.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e767_four.
Local Open Scope nat_scope.
Local Opaque thirdStart.
From L3 Require Import lin3e766_base lin3e566_law lin3e767_shift.
Local Open Scope nat_scope.
Local Transparent thirdStart.
Local Opaque horizonY horizonX rowPrice lin3e227_upper.tollL.
From L3 Require Import lin3e768_choose lin3e768_test lin3e769_high lin3e769_both lin3e769_paid.
Local Open Scope nat_scope.
Local Transparent thirdStart.
Definition slotTest P x (both:bool) :=
 let X:=(4^Z.of_nat P)%Z in
 let D:=(12*Z.of_nat P+16+4*x)%Z in
 Datatypes.orb (andb (Z.ltb (16*X+100) (4*x)) (Z.leb D (22*X)))
     (andb (negb both) (andb (Z.leb 0 x) (Z.leb D (6*X)))).
Lemma slot_iff P x both :
 slotTest P x both=true <-> if both then shiftedPrice P x else oneBand P x.
Proof.
 destruct both;unfold slotTest,oneBand,upperSlot,shiftedPrice;cbv zeta;
 rewrite Bool.orb_true_iff, !Bool.andb_true_iff, !Z.ltb_lt, !Z.leb_le;
 cbn [negb]; intuition discriminate.
Qed.
Definition bandCheck k :=
 let d:=d4K k 0 0 0 in let y:=horizonY k in
 if extra k then slotTest (dP d) (rowPrice d (thirdValue k 0) y) (needsCarry k) else true.
Definition bandCase k :=
 if extra k then
   if needsCarry k then bothShift k else phaseOne k
 else True.
Theorem band_decides k : 7<=k -> (bandCheck k=true <-> bandCase k).
Proof.
 intro K. set (x:=horizonX k). set (y:=horizonY k).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y. fold x y in X,Y.
 unfold bandCheck,bandCase. cbv zeta. fold x y.
 destruct (extra k) eqn:E;[|tauto].
 unfold extra,missing in E. cbv zeta in E. fold x y in E.
 rewrite !Bool.andb_true_iff,Nat.ltb_lt,Nat.eqb_eq in E. destruct E as [[J Even] _].
 pose proof (proj2 (third_room k (k-7) x y ltac:(lia) X Y)) as W.
 change (visits_left (S (k-7))<=thirdLength y) in W. pose proof (left_enough (S (k-7))) as L.
 assert (H:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (S (k-7))<=(y-9)/4) in W;lia).
 pose proof (phase_cases y H Even) as C.
 change (if needsCarry k then y=thirdDate (thirdLength y)+3 else y=S (thirdDate (thirdLength y))) in C.
 rewrite slot_iff. unfold bothShift,phaseOne. cbv zeta. fold x y.
 cbv beta iota zeta delta [thirdData desc base].
 rewrite (start_regular k x ltac:(lia) X).
 destruct (needsCarry k);tauto.
Qed.
Theorem band_return n R c :
 let k:=level n in
 7<=k -> bandCheck k=true -> thirdStart n R c ->
 exists dst,c -[L3]->* dst /\ beforeTwo n (rear k R) dst.
Proof.
 intros k K C. apply (band_decides k K) in C.
 unfold bandCase in C. unfold rear.
 destruct (extra k) eqn:E.
 - destruct (needsCarry k);[exact (third_shift n R c K C)|exact (third_one n R c K C)].
 - exact (third_retry n R c K (proj1 (test_old k) E)).
Qed.
