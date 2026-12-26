From BusyCoq Require Helper TM.
From L3 Require Import lin3m2_ahalf.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e224_rear lin3e227_relay lin3e281_clear lin3e279_rows lin3e197_span lin3b2_rle lin3c3_marker lin3h05_origin lin3h07_young lin3e233_train lin3e233_mark lin3e216_room lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e249_guard lin3h21_fail lin3h09_frozen lin3e242_limit lin3h25_failb lin3h12_token lin3h29_band lin3h23_blank lin3h25_all lin3e582_path.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Theorem return_hitB2 n Fb Q ds ss rr u x p b v c :
 let ka:=level n in let e:=finalSize (3+z3 (child_size ds) p) v in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss rr ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x ->
 hittenB_any ds ss rr u x (freeLeftT n Fb Q) p b v c ->
 exists y R dst, (p4 e<=Z.of_nat y<=11*p4 e)%Z /\
 mk6 *> lin3e197_span.behind e 0 0inf=den R 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb R (S Q) (zoneT ds (cleared ds ss rr (N.of_nat y)) []) dst.
Proof.
 intros ka e Young Room A K Bd Cap Carry Fall.
 destruct (restore_hitB2 _ _ _ _ _ _ _ _ _ _ A K Bd Cap Fall) as (y & Bs & Band & Ge & -> & Gap).
 fold e in Band |- *. pose proof (proj1 Band) as Low.
 destruct (store_death e 0 0inf fin_blank) as (R & U).
 exists y,R.
 assert (Y:3<=y).
 { assert (E1:1<=e) by (unfold e;unfold finalSize;exact (Nat.le_trans 1 2 _ (le_S _ _ (le_n 1)) (Nat.le_add_r 2 _))).
   pose proof (compare_p4 1 e E1) as U1.
   change (4<=p4 e)%Z in U1. pose proof (Z.le_trans _ _ _ U1 Low) as U2. clear - U2. lia. }
 specialize (Gap (y-2) R (upperP ka)). rewrite <-U in Gap.
 replace (y-2+2) with y in Gap by (clear - Y;lia).
 destruct (shift_tokenT n Fb Q u x Bs y (lin3e197_span.behind e 0 0inf) R _ Young Room Carry Ge Y Gap)
   as (dst & Path & Out).
 exists dst. exact (conj Band (conj U (conj Path Out))).
Qed.
Theorem exit_fail_B2 n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let e:=finalSize f v in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b (lin3m2_ahalf.WOv (S v) *> 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists y dst, (p4 e<=Z.of_nat y<=11*p4 e)%Z /\ c -[tm]->+ dst /\
 farBlank n Fb true e (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat y)) []) dst.
Proof.
 intros ka rr f e E Size K Band Young Room H Cap (F & R & Far & Free).
 destruct (exit_failB_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (return_hitB2 n Fb Q _ _ _ u x p b v mid Young Room Size K Band Cap Carry Fall)
   as (y & R' & dst & Bd & Keep & Move & A).
 exists y,dst.
 refine (conj Bd (conj (progress_trans _ _ _ _ Path Move) _)).
 intro g. apply (irr_blank n Fb true e 0 g). refine (conj fin_blank _).
 exists R'. exact (conj Keep A).
Qed.
