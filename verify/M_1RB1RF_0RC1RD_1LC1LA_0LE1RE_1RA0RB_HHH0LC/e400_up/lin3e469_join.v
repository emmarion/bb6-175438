From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e257_budget lin3e258_forecast lin3e258_scale lin3e261_birth lin3e267_class lin3e281_clear lin3e283_test lin3e299_loose lin3e300_plan lin3e338_segment lin3e344_last lin3e346_reset lin3e368_opening lin3e374_dates lin3e386_fund lin3e388_link lin3e38_lvl lin3e390_depth lin3e391_column lin3e401_six lin3e409_rows lin3e419_tune lin3e41_tow lin3e420_clock lin3e423_amount lin3e428_rows lin3e429_six lin3e42_fast lin3e435_exact lin3e435_six lin3e454_base lin3e468_below lin3e468_piece lin3e468_res lin3e469_same lin3e469_top lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e41_tow lin3e42_fast lin3e221_loop lin3e368_opening lin3e386_fund lin3e257_budget lin3e258_scale lin3e258_forecast lin3e390_depth lin3e374_dates lin3e388_link lin3e391_column lin3e401_six lin3e409_rows lin3e281_clear lin3e20_zone lin3e261_birth lin3e267_class lin3e283_test lin3e419_tune lin3e420_clock lin3e423_amount lin3e428_rows lin3e429_six lin3e299_loose lin3e300_plan lin3e435_exact lin3e435_six lin3e454_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
From L3 Require Import lin3e42_fast lin3e38_lvl lin3e346_reset.
Local Open Scope nat_scope.
Local Opaque lin3e283_scheme.rows_at outputB lin3e227_relay.balanceAt lin3e316_place.behind TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e344_last lin3e468_below lin3e468_res lin3e468_piece lin3e338_segment lin3e469_top lin3e469_same.
Local Open Scope nat_scope.
Definition last_record n p w base rest :=
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 let ds:=descriptors 3 D in let h:=height (threeD ka 3) (returnSize n) p in
 exists R v u src dst,
 let prev:=outputB 3 D ka irr fourMode 24 144 (brief (seedRow (D 3) u)) 191 in
 let top:=empty_top prev v in let out:=outputB 3 D ka irr fourMode 24 336 top 255 in
 let r:=remB ka irr 24 591 in
 let x:=column_input 3 D fourMode 591 r in let a:=forecast (D 3) x out in
 let Q:=Pnx (dP (D 3)) in
 offer_band h u /\ capped_bare ds h v R /\ missing_reserve (D 3) (x,out) /\
 let high:=reset_top (D 3) x out in let tail:=runsZ Q [loose Q a] R in
 c0 -[tm]->+ src /\ DatedBoth n irr bottomSix tail ds 24 fourMode 592 high src /\
 let current:=outputB 3 D ka irr fourMode 24 592 high 203 in
 ~canPay ds (D 4) fourMode 795 (remB ka irr 24 795) current /\
 c0 -[tm]->+ dst /\
 DatedBoth n irr bottomSix tail ds 24 fourMode 795 (outputB 3 D ka irr fourMode 24 592 high 203) dst /\
 rest=tail /\ Charges (PL ka 4) current /\ SectionR (last_classes (PL ka 3) (PL ka 4)) base rest.
Local Opaque SectionR Charges Reserve.
Theorem read_two n p w base :
 let ka:=level n in let irr:=branch n in let D:=payTable ka w in
 exact_prices ka irr 24 592 3 fourMode 203 ->
 (forall a b, Reserve (PL ka 4) (date592 ka irr D a b)) ->
 two_lower n p w base -> exists rest,last_record n p w base rest.
Proof.
 intros ka irr D Good M (R & v & u & src & dst & Offer & Train & Gap & Run & Start & Fail & Path & End & Shape).
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (L:LvD (D 3)) by exact (fifth_ok ka (ka+11) (ka+12) 3 K).
 assert (Class:fixedClass (D 3)) by
   exact (proj2 (proj2 (proj2 (ch45_K ka (ka+9) (ka+10) w (ka+11) (ka+12) 3 K)))).
 pose proof (priced_three 3 n irr bottomSix _ 3 (ka+7) (ka+8) 3 (ka+9) (ka+10) w
    24 fourMode 592 (date592 ka irr D u v) src 203 (four_ready ka w K) (proj1 clocks592)
    eq_refl Good L (regA_PL ka 4 K) (fourth_res ka w K) Class eq_refl (M u v) Start) as H.
 pose proof (last_piece _ _ _ _ _
   (Nat.le_trans 1 976 _ ltac:(lia) (proj1 (regPL ka 4 K))) Shape H) as S0.
 eexists. exists R,v,u,src,dst.
 exact (conj Offer (conj Train (conj Gap (conj Run (conj Start
   (conj Fail (conj Path (conj End (conj eq_refl (conj H S0)))))))))).
Qed.
Definition last_record6 := last_record 2 remSix 0.
