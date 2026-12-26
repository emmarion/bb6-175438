From BusyCoq Require Individual62 TM.
From L3 Require lin3e202_blank lin3e202_five lin3e216_room lin3e218_space lin3e221_blocks lin3e221_loop lin3e221_start lin3e222_five lin3e223_place lin3e223_return lin3e224_five lin3e224_rear lin3e225_contact lin3e225_five lin3e225_gap lin3e225_path lin3e226_exit lin3e226_path lin3e226_space lin3e231_exit lin3e234_scale lin3e241_exit lin3e241_fund lin3e248_decrease lin3e248_entry lin3e93_sweep.
From L3 Require Import lin3e248_decrease lin3e248_entry.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e202_five lin3e202_blank lin3e216_room lin3e221_blocks lin3e221_loop lin3e221_start lin3e223_place lin3e222_five lin3e223_return lin3e225_gap lin3e225_contact lin3e224_rear lin3e224_five lin3e225_path lin3e225_five lin3e218_space lin3e226_space lin3e226_exit lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK count5 lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque upperRemainder upperReturn lin3e223_eight.newGap lin3e223_lower.nextRear lin3e224_merge.highState lin3e92_inv.remT lin3e224_cross.qHigh.
Local Opaque lin3e224_guard.upperOK lin3e224_cross.highPaid highLeft highReturn lin3e225_born.childAt lin3e225_short.upperDebt lin3e225_short.upperMass.
Local Opaque lin3e222_child.ascent pending blocks lin3e222_values.childNumbers lin3e219_path.suffix8 bigToken.
From L3 Require Import lin3e226_path lin3e231_exit lin3e241_fund lin3e234_scale lin3e93_sweep lin3e241_exit.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque exitSize stackExit backGap lin3e226_train.trainResult.
Theorem interval24 z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists L u x y b,
 let left:=highLeft (pending 5 count5 12 L) (blocks 5 23 4) (bigToken u x) in
 carryData 5 17 2 u x /\ (p4 (exitSize 1)<=Z.of_nat y<=16*p4 (exitSize 1))%Z /\
 ((16*p4 z<=Z.of_nat b)%Z /\ b<=N.to_nat rear) /\
 c0 -[L3]->+ stackExit 1 left y b beyond.
Proof.
 intros Zlo Zhi. destruct (interval_start z Zlo Zhi) as (L & v & g & h & c & Cap & F & H & P & I).
 destruct (reach_merge L v g h beyond c H I)
   as (s & m & u & x & rho & a & C & T & Y & U & O & Path).
 pose proof (far_limit 1 5 1 v g h s H (proj1 C)) as M.
 pose proof (far_funds 1 5 1 v g h H) as Z0.
 destruct (high_return 1 d24 (upperRemainder 5 s (behind v g)) rho a (pending 5 count5 12 L)
   (blocks 5 23 4) (bigToken u x) (backGap 1 1 v g h) beyond U O (conj Y M) Z0)
   as (R & D & A & t & cost & W & gap & J & Len & V & G & Run & Ret).
 pose proof (supply_funds z _ _ _ _ _ _ _ _ _ _ _ _ Zlo H F J G) as High.
 assert (Funds:(32*p4 (exitSize 1)<=Z.of_nat gap)%Z).
 { pose proof (compare_p4 _ _ (Nat.le_trans _ _ _ (proj1 (later_scale 1)) Zlo)). lia. }
 pose proof (stop_limit 1 d24 _ _ _ _ U M J) as Z1.
 destruct (bounded_exit 1 _ W gap D Len V Funds
    (highLeft (pending 5 count5 12 L) (blocks 5 23 4) (bigToken u x)) (3+t) beyond Z1)
   as (y & b & End & Token & Price & _).
 pose proof (proj2 (supply_exit z 1 _ W gap b Zlo D Len V High Price)) as Bound.
 exists L. exists u,x,y,b. cbv zeta.
 exact (conj T (conj Token (conj (conj Bound (spent _ _ _ _ _ _ _ Cap (second_spend _ _ _ _ _ _ H) (child_spend _ _) (exit_spend 1 _ D) G Price))
   (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Path
     (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Ret End))))))).
Qed.
